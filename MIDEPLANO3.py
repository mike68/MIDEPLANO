# -*- coding: utf-8 -*-

import tkinter as tk
from tkinter import filedialog, messagebox
from PIL import Image, ImageTk
import fitz
import math
import os
import sys
import json
import copy
import io
import urllib.parse
import urllib.request
from PIL import ImageDraw, ImageFont

try:
    import ezdxf
except Exception:
    ezdxf = None


def ruta_recurso(nombre):
    if hasattr(sys, "_MEIPASS"):
        return os.path.join(sys._MEIPASS, nombre)
    return os.path.join(os.path.dirname(os.path.abspath(__file__)), nombre)


class MidePlano:
    def __init__(self, root):
        self.root = root
        self.root.title("MIDEPLANO3")

        self.doc = None
        self.ruta_pdf_actual = None
        self._calibracion_pendiente = None
        self.pagina_actual = 0
        self.total_paginas = 0
        self.zoom_pdf = 8.0  # Renderizado de máxima calidad del PDF
        self.rotacion = 0

        self.img_original = None
        self.img_gris = None
        self.img_pdf_transparente = None
        self.fondo_planta_img = None
        self.fondo_planta_tipo = None
        self.dxf_cargado = False
        self.ruta_dxf_actual = None
        self.dxf_entidades = []
        self.dxf_bbox_real = None
        self.complementos_crs = "EPSG:25830"
        self.img_tk = None
        self.scale = 1.0
        self.offset_x = 20
        self.offset_y = 20
        self.pan_inicio_x = 0
        self.pan_inicio_y = 0

        # DXF externo cargado como capa vectorial/georreferenciada
        self.dxf_cargado = False
        self.ruta_dxf_actual = None
        self.dxf_entidades = []
        self.dxf_sistema = "ETRS89"
        self.dxf_bbox_real = None

        self.orto = False
        self.snap = False

        self.calibracion_activa = False
        self.calibracion_tipo = None
        self.modo_cal_dist = False
        self.modo_coord = False
        self.dist_calibrada = False
        self.coord_calibrada = False
        self.coord_click = 0
        self.coord_p1_img = None
        self.coord_p2_img = None
        self.coord_p1_real = None
        self.coord_p2_real = None
        self.coord_scale = None
        self.coord_rot = None

        self.modo_superficie = False
        self.modo_poligonal = False
        self.modo_angulo = False
        self.modo_borrar = False
        self.editar_superficie = False
        self.editar_poligonal = False

        self.estado_click = 0
        self.puntos = {"A": None, "B": None, "C": None, "D": None}
        self.puntos_superficie = []
        self.superficie_cerrada = False
        self.puntos_poligonal = []
        self.poligonales = []
        self.puntos_angulo = []
        self.angulo_valor = None
        self.angulos = []

        self.mediciones = []
        self.superficies = []

        self.historial = []
        self._historial_edit_guardado = False
        self.vertice_arrastre = None

        self.crear_interfaz()
        self.crear_menu()
        self.vincular_eventos()

    # ============================================================
    # INTERFAZ
    # ============================================================

    def crear_interfaz(self):
        self.root.after(100, lambda: self.root.state("zoomed"))

        self.frame = tk.Frame(self.root)
        self.frame.pack(fill=tk.BOTH, expand=True)

        self.canvas = tk.Canvas(self.frame, bg="#6f6f6f", cursor="cross")
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        self.panel = tk.Frame(self.frame, width=285, bg="#f2f2f2", padx=4, pady=3)
        self.panel.pack(side=tk.RIGHT, fill=tk.Y)
        self.panel.pack_propagate(False)

        self.crear_panel_pdf()
        self.crear_panel_precision()
        self.crear_panel_modo()
        self.crear_panel_calibracion()
        self.crear_panel_medicion()
        self.crear_panel_superficie()
        self.crear_panel_poligonal()
        self.crear_panel_angulo()
        self.crear_panel_borrar()
        self.configurar_ayuda_botones_inactivos()
        self.actualizar_indicador_calibracion()
        self.actualizar_indicador_modo()

        self.estado = tk.Label(self.root, text="Abra un plano PDF", anchor="w", font=("Arial", 8))
        self.estado.pack(fill=tk.X)

    def crear_bloque(self, titulo):
        frame = tk.LabelFrame(self.panel, text=titulo, bg="#f2f2f2", font=("Arial", 8, "bold"), padx=4, pady=3)
        frame.pack(fill=tk.X, pady=(0, 2))
        return frame

    def crear_panel_pdf(self):
        frame = self.crear_bloque("Plano PDF")

        fila = tk.Frame(frame, bg="#f2f2f2")
        fila.pack(fill=tk.X)

        tk.Button(fila, text="◀", width=3, command=self.pagina_anterior).pack(side=tk.LEFT)
        self.var_pagina = tk.StringVar(value="- / -")
        tk.Label(fila, textvariable=self.var_pagina, width=8, bg="#f2f2f2", font=("Arial", 8)).pack(side=tk.LEFT, padx=2)
        tk.Button(fila, text="▶", width=3, command=self.pagina_siguiente).pack(side=tk.LEFT)

        self.var_ir_pagina = tk.StringVar()
        tk.Entry(fila, textvariable=self.var_ir_pagina, width=5, font=("Arial", 8)).pack(side=tk.LEFT, padx=(4, 1))
        tk.Button(fila, text="Ir", width=3, command=self.ir_a_pagina).pack(side=tk.LEFT)

        fila_rot = tk.Frame(frame, bg="#f2f2f2")
        fila_rot.pack(fill=tk.X, pady=(1, 0))
        tk.Button(fila_rot, text="⟲ 90°", command=self.girar_izquierda, font=("Arial", 8, "bold"), height=1).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 1))
        tk.Button(fila_rot, text="90° ⟳", command=self.girar_derecha, font=("Arial", 8, "bold"), height=1).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(1, 0))

    def crear_panel_precision(self):
        frame = self.crear_bloque("Precisión")
        fila = tk.Frame(frame, bg="#f2f2f2")
        fila.pack(fill=tk.X)

        self.btn_orto = tk.Button(fila, text="ORTO OFF", command=self.toggle_orto, font=("Arial", 8, "bold"))
        self.btn_orto.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 1))
        self.btn_snap = tk.Button(fila, text="SNAP OFF", command=self.toggle_snap, font=("Arial", 8, "bold"))
        self.btn_snap.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(1, 0))

        fila_radio = tk.Frame(frame, bg="#f2f2f2")
        fila_radio.pack(fill=tk.X, pady=(1, 0))
        tk.Label(fila_radio, text="Radio SNAP:", bg="#f2f2f2", font=("Arial", 8)).pack(side=tk.LEFT)
        self.radio_snap_var = tk.StringVar(value="8")
        tk.Entry(fila_radio, textvariable=self.radio_snap_var, width=5, font=("Arial", 8)).pack(side=tk.LEFT, padx=(4, 2))
        tk.Label(fila_radio, text="px", bg="#f2f2f2", font=("Arial", 8)).pack(side=tk.LEFT)

    def crear_panel_modo(self):
        # Indicadores compactos en una sola fila para ahorrar espacio vertical.
        frame = self.crear_bloque("Estado")
        fila = tk.Frame(frame, bg="#f2f2f2")
        fila.pack(fill=tk.X)

        self.modo_actual_var = tk.StringVar(value="SIN PDF")
        self.modo_actual_label = tk.Label(
            fila,
            textvariable=self.modo_actual_var,
            bg="#ffffff",
            fg="#1f4e79",
            relief="sunken",
            font=("Arial", 8, "bold"),
            anchor="center",
            height=1
        )
        self.modo_actual_label.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 1))

        self.indicador_calibrado_var = tk.StringVar(value="")
        self.indicador_calibrado = tk.Label(
            fila,
            textvariable=self.indicador_calibrado_var,
            bg="#ffffff",
            fg="red",
            relief="sunken",
            font=("Arial", 8, "bold"),
            anchor="center",
            height=1
        )
        self.indicador_calibrado.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(1, 0))

    def actualizar_indicador_modo(self):
        if not hasattr(self, "modo_actual_var"):
            return

        if self.img_original is None:
            texto = "SIN PDF"
            color = "#666666"
        elif self.modo_cal_dist or self.modo_coord:
            texto = "CALIBRANDO"
            color = "#8a5a00"
        elif self.modo_superficie or self.editar_superficie:
            texto = "SUPERFICIE"
            color = "green"
        elif self.modo_poligonal or self.editar_poligonal:
            texto = "POLIGONAL"
            color = "#e67800"
        elif self.modo_angulo:
            texto = "ÁNGULO"
            color = "#8000c8"
        elif self.modo_borrar:
            texto = "BORRAR"
            color = "#a00000"
        else:
            texto = "DISTANCIA"
            color = "#1f4e79"

        self.modo_actual_var.set(texto)
        self.modo_actual_label.config(fg=color)

    def crear_panel_calibracion(self):
        self.frame_calibracion = self.crear_bloque("Calibración")
        self.frame_cal_selector = tk.Frame(self.frame_calibracion, bg="#f2f2f2")
        self.frame_cal_selector.pack(fill=tk.X)

        tk.Button(self.frame_cal_selector, text="Distancia conocida", command=self.activar_calibracion_distancia, font=("Arial", 8, "bold")).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 1))
        tk.Button(self.frame_cal_selector, text="Coordenadas conocidas", command=self.activar_calibracion_coord, font=("Arial", 8, "bold")).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(1, 0))

        self.frame_cal_dist = tk.Frame(self.frame_calibracion, bg="#f2f2f2")
        tk.Label(self.frame_cal_dist, text="1) Introduzca distancia real A-B\n2) Pinche A y B en el plano", bg="#f2f2f2", font=("Arial", 8), justify="left").pack(anchor="w", pady=(1, 1))
        self.dist_calibracion_var = tk.StringVar()
        tk.Entry(self.frame_cal_dist, textvariable=self.dist_calibracion_var, font=("Arial", 8)).pack(fill=tk.X)
        self.dist_calibracion_var.trace_add("write", lambda *args: self.actualizar_calculos())

        self.frame_cal_coord = tk.Frame(self.frame_calibracion, bg="#f2f2f2")
        tk.Label(self.frame_cal_coord, text="1) Introduzca coordenadas reales\n2) Pinche P1 y P2 en el plano", bg="#f2f2f2", font=("Arial", 8), justify="left").pack(anchor="w", pady=(1, 1))
        self.x1_var = tk.StringVar(); self.y1_var = tk.StringVar(); self.x2_var = tk.StringVar(); self.y2_var = tk.StringVar()
        self.crear_fila_xy(self.frame_cal_coord, "P1", self.x1_var, self.y1_var)
        self.crear_fila_xy(self.frame_cal_coord, "P2", self.x2_var, self.y2_var)
        tk.Button(self.frame_cal_coord, text="Aplicar coordenadas", command=self.aplicar_calibracion_coord, font=("Arial", 8, "bold")).pack(fill=tk.X, pady=(1, 0))

        self.frame_cal_estado = tk.Frame(self.frame_calibracion, bg="#f2f2f2")
        self.cal_estado_var = tk.StringVar(value="Sin calibración")
        tk.Label(self.frame_cal_estado, textvariable=self.cal_estado_var, bg="white", relief="sunken", font=("Arial", 8, "bold"), height=2, anchor="center").pack(fill=tk.X)
        tk.Button(self.frame_cal_estado, text="Reiniciar calibración", command=self.reiniciar_calibracion_total, font=("Arial", 8)).pack(fill=tk.X, pady=(1, 0))
        self.frame_cal_estado.pack(fill=tk.X, pady=(1, 0))

    def crear_fila_xy(self, parent, texto, var_x, var_y):
        fila = tk.Frame(parent, bg="#f2f2f2")
        fila.pack(fill=tk.X, pady=(0, 2))
        tk.Label(fila, text=texto, width=3, bg="#f2f2f2", font=("Arial", 8, "bold")).pack(side=tk.LEFT)
        tk.Label(fila, text="X", bg="#f2f2f2", font=("Arial", 8)).pack(side=tk.LEFT)
        tk.Entry(fila, textvariable=var_x, width=11, font=("Arial", 8)).pack(side=tk.LEFT, padx=(1, 2))
        tk.Label(fila, text="Y", bg="#f2f2f2", font=("Arial", 8)).pack(side=tk.LEFT)
        tk.Entry(fila, textvariable=var_y, width=11, font=("Arial", 8)).pack(side=tk.LEFT, padx=(2, 0))

    def crear_panel_medicion(self):
        frame = self.crear_bloque("Medición")
        frame_resultado = tk.LabelFrame(frame, text="Distancia", bg="#f2f2f2", font=("Arial", 8, "bold"), padx=3, pady=2)
        frame_resultado.pack(fill=tk.X, pady=(0, 1))
        self.dist_medida_var = tk.StringVar()
        tk.Label(frame_resultado, textvariable=self.dist_medida_var, font=("Arial", 8, "bold"), bg="white", relief="sunken", anchor="center", height=1).pack(fill=tk.X)

        frame_coord = tk.LabelFrame(frame, text="Coordenada designada", bg="#f2f2f2", font=("Arial", 8, "bold"), padx=3, pady=2)
        frame_coord.pack(fill=tk.X)
        self.coord_result_var = tk.StringVar()
        tk.Label(frame_coord, textvariable=self.coord_result_var, font=("Arial", 8, "bold"), bg="white", relief="sunken", anchor="center", height=2).pack(fill=tk.X)

    def crear_panel_superficie(self):
        frame = self.crear_bloque("Superficie")
        fila = tk.Frame(frame, bg="#f2f2f2")
        fila.pack(fill=tk.X)
        self.btn_superficie = tk.Button(fila, text="Superficie ON/OFF", command=self.toggle_superficie, font=("Arial", 8, "bold"), state=tk.DISABLED)
        self.btn_superficie.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 1))
        self.btn_reiniciar_superficie = tk.Button(fila, text="Reset", command=self.reiniciar_superficie, font=("Arial", 8), state=tk.DISABLED)
        self.btn_reiniciar_superficie.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(1, 0))
        self.btn_editar_superficie = tk.Button(frame, text="Editar superficie OFF", command=self.toggle_editar_superficie, font=("Arial", 8, "bold"), state=tk.DISABLED)
        self.btn_editar_superficie.pack(fill=tk.X, pady=(1, 1))
        fila_res = tk.Frame(frame, bg="#f2f2f2")
        fila_res.pack(fill=tk.X)
        self.superficie_var = tk.StringVar(); self.perimetro_var = tk.StringVar()
        tk.Label(fila_res, textvariable=self.superficie_var, font=("Arial", 8, "bold"), bg="white", relief="sunken", width=14).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 1))
        tk.Label(fila_res, textvariable=self.perimetro_var, font=("Arial", 8, "bold"), bg="white", relief="sunken", width=14).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(1, 0))

    def crear_panel_poligonal(self):
        frame = self.crear_bloque("Longitud poligonal")
        fila = tk.Frame(frame, bg="#f2f2f2")
        fila.pack(fill=tk.X)
        self.btn_poligonal = tk.Button(fila, text="Poligonal ON/OFF", command=self.toggle_poligonal, font=("Arial", 8, "bold"), state=tk.DISABLED)
        self.btn_poligonal.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 1))
        self.btn_reiniciar_poligonal = tk.Button(fila, text="Reset", command=self.reiniciar_poligonal, font=("Arial", 8), state=tk.DISABLED)
        self.btn_reiniciar_poligonal.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(1, 0))
        self.btn_editar_poligonal = tk.Button(frame, text="Editar poligonal OFF", command=self.toggle_editar_poligonal, font=("Arial", 8, "bold"), state=tk.DISABLED)
        self.btn_editar_poligonal.pack(fill=tk.X, pady=(1, 1))
        self.poligonal_var = tk.StringVar()
        tk.Label(frame, textvariable=self.poligonal_var, font=("Arial", 8, "bold"), bg="white", relief="sunken", anchor="center", height=1).pack(fill=tk.X)

    def crear_panel_angulo(self):
        frame = self.crear_bloque("Ángulo")
        fila = tk.Frame(frame, bg="#f2f2f2")
        fila.pack(fill=tk.X)
        self.btn_angulo = tk.Button(fila, text="Ángulo ON/OFF", command=self.toggle_angulo, font=("Arial", 8, "bold"), state=tk.DISABLED)
        self.btn_angulo.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 1))
        self.btn_reset_angulo = tk.Button(fila, text="Reset", command=self.reiniciar_angulo, font=("Arial", 8), state=tk.DISABLED)
        self.btn_reset_angulo.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(1, 0))
        self.angulo_var = tk.StringVar()
        tk.Label(frame, textvariable=self.angulo_var, font=("Arial", 8, "bold"), bg="white", relief="sunken", anchor="center", height=1).pack(fill=tk.X, pady=(1, 0))

    def crear_panel_borrar(self):
        frame = self.crear_bloque("Edición rápida")
        self.btn_borrar = tk.Button(
            frame,
            text="Borrar OFF",
            command=self.toggle_borrar,
            font=("Arial", 8, "bold"),
            state=tk.DISABLED
        )
        self.btn_borrar.pack(fill=tk.X)

    def cargar_logo(self):
        for ruta in [ruta_recurso("rosa vientos.jpg"), ruta_recurso("rosa_vientos.jpg"), ruta_recurso("logo.jpg"), ruta_recurso("logo.png")]:
            if os.path.exists(ruta):
                try:
                    img = Image.open(ruta).convert("RGB")
                    img.thumbnail((90, 58), Image.Resampling.LANCZOS)
                    self.logo_tk = ImageTk.PhotoImage(img)
                    tk.Label(self.logo_frame, image=self.logo_tk, bg="#f2f2f2").pack()
                    return
                except Exception:
                    pass

    def crear_menu(self):
        menu = tk.Menu(self.root)

        archivo = tk.Menu(menu, tearoff=0)
        archivo.add_command(label="Abrir PDF", command=self.abrir_pdf)
        archivo.add_command(label="Abrir DXF", command=self.abrir_dxf)
        archivo.add_command(label="Quitar DXF cargado", command=self.quitar_dxf_cargado)
        archivo.add_separator()
        archivo.add_command(label="Guardar PDF rotulado", command=self.guardar_pdf_rotulado)
        archivo.add_command(label="Guardar DXF", command=self.guardar_dxf)
        archivo.add_separator()
        archivo.add_command(label="Salir", command=self.root.quit)
        menu.add_cascade(label="Archivo", menu=archivo)

        self.menu_complementos = tk.Menu(menu, tearoff=0)
        self.menu_complementos.add_command(label="Cargar PNOA", command=self.cargar_pnoa, state=tk.DISABLED)
        self.menu_complementos.add_command(label="Cargar World Imagery", command=self.cargar_world_imagery, state=tk.DISABLED)
        self.menu_complementos.add_separator()
        self.menu_complementos.add_command(label="Quitar fondo", command=self.quitar_fondo_complemento, state=tk.DISABLED)
        menu.add_cascade(label="Complementos de planta", menu=self.menu_complementos)

        ayuda = tk.Menu(menu, tearoff=0)
        ayuda.add_command(label="Info", command=self.mostrar_info)
        ayuda.add_command(label="Acerca de...", command=self.acerca_de)
        menu.add_cascade(label="Ayuda", menu=ayuda)

        self.root.config(menu=menu)

    def mostrar_info(self):
        texto = (
            "MIDEPLANO3 - Instrucciones resumidas\n\n"
            "1. Abra un PDF desde Archivo > Abrir PDF.\n"
            "2. Calibre el plano por distancia conocida o por coordenadas conocidas.\n"
            "3. Use la rueda del ratón para zoom y botón derecho arrastrado para pan.\n"
            "4. ORTO fuerza medidas horizontales/verticales. SNAP ajusta al píxel oscuro próximo.\n"
            "5. Medición: pinche C y D. Cada distancia queda rotulada en rojo.\n"
            "6. Superficie: active, pinche vértices y cierre con botón derecho. Queda en verde.\n"
            "7. Poligonal: active, pinche vértices y finalice con botón derecho. Queda en naranja.\n"
            "8. Ángulo: active y pinche tres puntos; el segundo es el vértice.\n"
            "9. Editar superficie/poligonal permite arrastrar vértices.\n"
            "10. ESC deshace el último paso.\n"
            "11. Archivo permite abrir/cerrar DXF, guardar PDF rotulado, DXF y calibración adjunta.\n12. Complementos permite cargar PNOA o World Imagery como fondo."
        )
        messagebox.showinfo("Info MIDEPLANO3", texto)

    def acerca_de(self):
        ventana = tk.Toplevel(self.root)
        ventana.title("Acerca de MIDEPLANO3")
        ventana.resizable(False, False)
        ventana.configure(bg="white")
        cont = tk.Frame(ventana, bg="white", padx=18, pady=14)
        cont.pack(fill=tk.BOTH, expand=True)

        try:
            for ruta in [ruta_recurso("rosa vientos.jpg"), ruta_recurso("rosa_vientos.jpg"), ruta_recurso("logo.jpg"), ruta_recurso("logo.png")]:
                if os.path.exists(ruta):
                    img = Image.open(ruta).convert("RGB")
                    img.thumbnail((170, 115), Image.Resampling.LANCZOS)
                    self.logo_about_tk = ImageTk.PhotoImage(img)
                    tk.Label(cont, image=self.logo_about_tk, bg="white").pack(pady=(0, 8))
                    break
        except Exception:
            pass

        tk.Label(cont, text="MIDEPLANO3", font=("Arial", 14, "bold"), bg="white").pack()
        tk.Label(cont, text="(c) Miguel Ángel López Gaitano 2026", font=("Arial", 10), bg="white").pack(pady=(6, 10))
        tk.Button(cont, text="Cerrar", command=ventana.destroy, width=14).pack()

    def configurar_ayuda_botones_inactivos(self):
        self._botones_con_ayuda = []
        for nombre in [
            "btn_superficie", "btn_reiniciar_superficie", "btn_editar_superficie",
            "btn_poligonal", "btn_reiniciar_poligonal", "btn_editar_poligonal",
            "btn_angulo", "btn_reset_angulo", "btn_borrar"
        ]:
            if hasattr(self, nombre):
                boton = getattr(self, nombre)
                self._botones_con_ayuda.append(boton)
                boton.bind("<Button-1>", lambda e, b=boton: self.mostrar_ayuda_boton_inactivo(e, b), add="+")

    def motivo_boton_inactivo(self, boton):
        calibrado = self.factor_escala() is not None
        if boton in [self.btn_superficie, self.btn_poligonal, self.btn_angulo, self.btn_reiniciar_superficie, self.btn_reiniciar_poligonal, self.btn_reset_angulo, self.btn_borrar, self.btn_editar_superficie, self.btn_editar_poligonal] and not calibrado:
            return "Primero debe realizar o cargar una calibración."
        if boton == self.btn_superficie:
            if self.modo_poligonal or self.editar_poligonal:
                return "Desactive primero el modo poligonal."
            if self.modo_angulo:
                return "Desactive primero el modo ángulo."
            if self.modo_borrar:
                return "Desactive primero el modo borrar."
        if boton == self.btn_poligonal:
            if self.modo_superficie or self.editar_superficie:
                return "Desactive primero el modo superficie."
            if self.modo_angulo:
                return "Desactive primero el modo ángulo."
            if self.modo_borrar:
                return "Desactive primero el modo borrar."
        if boton == self.btn_editar_superficie and not self.superficies:
            return "No hay ninguna superficie terminada para editar."
        if boton == self.btn_editar_poligonal and not (self.poligonales or self.puntos_poligonal):
            return "No hay ninguna poligonal para editar."
        if boton == self.btn_borrar and not (self.mediciones or self.superficies or self.poligonales or self.angulos):
            return "No hay elementos dibujados para borrar."
        return "Esta función no está disponible en el modo actual."

    def mostrar_ayuda_boton_inactivo(self, event, boton):
        try:
            if str(boton.cget("state")) != tk.DISABLED:
                return
        except Exception:
            return
        texto = self.motivo_boton_inactivo(boton)
        self.mostrar_globo(event.x_root, event.y_root, texto)

    def mostrar_globo(self, x, y, texto):
        try:
            if hasattr(self, "_tooltip") and self._tooltip.winfo_exists():
                self._tooltip.destroy()
        except Exception:
            pass
        self._tooltip = tk.Toplevel(self.root)
        self._tooltip.wm_overrideredirect(True)
        self._tooltip.wm_geometry(f"+{x + 12}+{y + 12}")
        label = tk.Label(
            self._tooltip,
            text=texto,
            bg="#fff8c6",
            fg="black",
            relief="solid",
            borderwidth=1,
            font=("Arial", 8),
            padx=6,
            pady=3,
            justify="left"
        )
        label.pack()
        self._tooltip.after(2500, self._tooltip.destroy)

    def actualizar_indicador_calibracion(self):
        if not hasattr(self, "indicador_calibrado_var"):
            return

        # Sin PDF/DXF abierto no se muestra ningún estado de calibración.
        if self.img_original is None:
            self.indicador_calibrado_var.set("")
            self.actualizar_menu_complementos()
            return

        calibrado = self.factor_escala() is not None
        if calibrado:
            self.indicador_calibrado_var.set("CALIBRADO")
            self.indicador_calibrado.config(fg="green")
        else:
            self.indicador_calibrado_var.set("SIN CALIBRAR")
            self.indicador_calibrado.config(fg="red")
        self.actualizar_menu_complementos()

    def actualizar_menu_complementos(self):
        if not hasattr(self, "menu_complementos"):
            return
        activo = bool(self.img_original is not None and self.coord_calibrada and self.coord_scale and self.coord_rot is not None)
        estado = tk.NORMAL if activo else tk.DISABLED
        try:
            self.menu_complementos.entryconfig("Cargar PNOA", state=estado)
            self.menu_complementos.entryconfig("Cargar World Imagery", state=estado)
            self.menu_complementos.entryconfig("Quitar fondo", state=(tk.NORMAL if self.fondo_planta_img is not None else tk.DISABLED))
        except Exception:
            pass


    # ============================================================
    # PDF
    # ============================================================

    def ruta_calibracion_para_pdf(self, ruta_pdf):
        base, _ = os.path.splitext(ruta_pdf)
        return base + "-calib.json"

    def leer_calibracion_asociada(self, ruta_pdf):
        ruta_json = self.ruta_calibracion_para_pdf(ruta_pdf)
        if not os.path.exists(ruta_json):
            return None
        try:
            with open(ruta_json, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception as e:
            messagebox.showwarning("Calibración no cargada", f"Existe archivo de calibración, pero no se pudo leer:\n{e}")
            return None

    def factores_escala_calibracion_guardada(self, datos):
        """
        Devuelve los factores para adaptar puntos guardados en JSON al tamaño renderizado actual.
        Esto corrige calibraciones recuperadas cuando el PDF se abrió con otra resolución,
        otra versión del programa, o cuando se trata de un PDF rotulado generado como imagen.
        """
        if self.img_original is None:
            return 1.0, 1.0

        ancho_actual, alto_actual = self.img_original.size

        ancho_guardado = datos.get("image_width") or datos.get("ancho_imagen")
        alto_guardado = datos.get("image_height") or datos.get("alto_imagen")

        try:
            ancho_guardado = float(ancho_guardado)
            alto_guardado = float(alto_guardado)
        except (TypeError, ValueError):
            return 1.0, 1.0

        if ancho_guardado <= 0 or alto_guardado <= 0:
            return 1.0, 1.0

        return ancho_actual / ancho_guardado, alto_actual / alto_guardado

    def recalcular_transformacion_coord_desde_puntos(self):
        """Recalcula escala y rotación de coordenadas reales usando P1/P2 ya adaptados al render actual."""
        x1i, y1i = self.coord_p1_img
        x2i, y2i = self.coord_p2_img
        x1r, y1r = self.coord_p1_real
        x2r, y2r = self.coord_p2_real

        dx_img = x2i - x1i
        dy_img = -(y2i - y1i)
        dx_real = x2r - x1r
        dy_real = y2r - y1r

        dist_img = math.hypot(dx_img, dy_img)
        dist_real = math.hypot(dx_real, dy_real)

        if dist_img == 0 or dist_real == 0:
            self.coord_scale = None
            self.coord_rot = None
            self.coord_calibrada = False
            return

        self.coord_scale = dist_real / dist_img
        self.coord_rot = math.atan2(dy_real, dx_real) - math.atan2(dy_img, dx_img)

    def aplicar_calibracion_asociada(self, datos):
        try:
            self.calibracion_activa = True
            self.calibracion_tipo = datos.get("tipo")
            self.dist_calibrada = bool(datos.get("dist_calibrada", False))
            self.coord_calibrada = bool(datos.get("coord_calibrada", False))

            distancia_real = datos.get("distancia_real", "")
            self.dist_calibracion_var.set(str(distancia_real))

            # Las coordenadas de calibración se guardan en píxeles de la imagen renderizada.
            # Si el PDF original fue guardado como PDF rotulado, o si cambia la calidad de renderizado,
            # el tamaño de la imagen puede variar al volver a abrirlo. Por eso se guarda también el tamaño
            # de la imagen y aquí se reescala cada punto al tamaño actual renderizado.
            escala_x, escala_y = self.factores_escala_calibracion_guardada(datos)

            def punto_img(v):
                if not v:
                    return None
                return (float(v[0]) * escala_x, float(v[1]) * escala_y)

            puntos = datos.get("puntos", {}) or {}
            for k in ["A", "B", "C", "D"]:
                self.puntos[k] = punto_img(puntos.get(k))

            def tup_real(nombre):
                v = datos.get(nombre)
                return (float(v[0]), float(v[1])) if v else None

            self.coord_p1_img = punto_img(datos.get("coord_p1_img"))
            self.coord_p2_img = punto_img(datos.get("coord_p2_img"))
            self.coord_p1_real = tup_real("coord_p1_real")
            self.coord_p2_real = tup_real("coord_p2_real")

            # Recalculamos escala y rotación desde los puntos transformados para evitar errores acumulados
            # cuando el tamaño renderizado ha cambiado.
            if self.coord_calibrada and self.coord_p1_img and self.coord_p2_img and self.coord_p1_real and self.coord_p2_real:
                self.recalcular_transformacion_coord_desde_puntos()
            else:
                sx = datos.get("coord_scale")
                sr = datos.get("coord_rot")
                self.coord_scale = float(sx) if sx is not None else None
                self.coord_rot = float(sr) if sr is not None else None

            # Al cargar una calibración queda directamente preparado para medición de distancia C-D.
            self.modo_cal_dist = False
            self.modo_coord = False
            self.modo_superficie = False
            self.modo_poligonal = False
            self.modo_angulo = False
            self.modo_borrar = False
            self.editar_superficie = False
            self.editar_poligonal = False
            self.estado_click = 2
            self.frame_cal_dist.pack_forget()
            self.frame_cal_coord.pack_forget()
            if hasattr(self, "btn_superficie"):
                self.btn_superficie.config(text="Superficie OFF", relief=tk.RAISED)
            if hasattr(self, "btn_poligonal"):
                self.btn_poligonal.config(text="Poligonal OFF", relief=tk.RAISED)
            if hasattr(self, "btn_angulo"):
                self.btn_angulo.config(text="Ángulo OFF", relief=tk.RAISED)
            if hasattr(self, "btn_borrar"):
                self.btn_borrar.config(text="Borrar OFF", relief=tk.RAISED)
                self.canvas.config(cursor="cross")

            escala = self.factor_escala()
            if escala is not None:
                if self.coord_calibrada:
                    self.cal_estado_var.set(f"Calibrado por coordenadas\nEscala: {escala:.6f} m/px")
                else:
                    self.cal_estado_var.set(f"Calibrado por distancia\nEscala: {escala:.6f} m/px")
            else:
                self.cal_estado_var.set("Sin calibración")

        except Exception as e:
            messagebox.showwarning("Calibración no aplicada", f"No se pudo aplicar la calibración asociada:\n{e}")

    def abrir_pdf(self):
        ruta = filedialog.askopenfilename(title="Seleccionar plano PDF", filetypes=[("Archivos PDF", "*.pdf")])
        if not ruta:
            return
        try:
            self.doc = fitz.open(ruta)
            self.ruta_pdf_actual = ruta
            self.total_paginas = len(self.doc)
            self.pagina_actual = 0
            self.rotacion = 0
            self._calibracion_pendiente = self.leer_calibracion_asociada(ruta)

            if self._calibracion_pendiente:
                pagina_guardada = int(self._calibracion_pendiente.get("pagina", 1))
                self.pagina_actual = max(0, min(self.total_paginas - 1, pagina_guardada - 1))
                self.rotacion = int(self._calibracion_pendiente.get("rotacion", 0)) % 360

            self.root.title(f"MIDEPLANO3 - {ruta}")
            self.cargar_pagina()

            if self._calibracion_pendiente:
                self.aplicar_calibracion_asociada(self._calibracion_pendiente)
                self._calibracion_pendiente = None
                self.actualizar_estado_botones()
                self.actualizar_indicador_calibracion()
                self.dibujar()
                self.estado.config(text="Calibración asociada cargada automáticamente. Modo medición de distancia activo.")
            else:
                self.actualizar_estado_botones()
                self.actualizar_indicador_calibracion()

        except Exception as e:
            messagebox.showerror("Error", f"No se pudo abrir el PDF:\n{e}")

    def cargar_pagina(self):
        if self.doc is None:
            return
        pagina = self.doc[self.pagina_actual]
        matriz = fitz.Matrix(self.zoom_pdf, self.zoom_pdf)
        pix = pagina.get_pixmap(matrix=matriz, alpha=False)
        img = Image.frombytes("RGB", [pix.width, pix.height], pix.samples)
        if self.rotacion != 0:
            img = img.rotate(self.rotacion, expand=True)
        self.img_original = img
        self.img_gris = self.img_original.convert("L")
        self.img_pdf_transparente = None
        self.fondo_planta_img = None
        self.fondo_planta_tipo = None
        self.var_pagina.set(f"{self.pagina_actual + 1} / {self.total_paginas}")
        self.var_ir_pagina.set(str(self.pagina_actual + 1))
        self.reiniciar_calibracion_total(redibujar=False)
        self.reiniciar_superficie(redibujar=False)
        self.reiniciar_poligonal(redibujar=False)
        self.reiniciar_angulo(redibujar=False)
        self.ajustar_plano_a_ventana()
        self.actualizar_indicador_calibracion()
        self.dibujar()

    def pagina_anterior(self):
        if self.doc is not None and self.pagina_actual > 0:
            self.pagina_actual -= 1
            self.cargar_pagina()

    def pagina_siguiente(self):
        if self.doc is not None and self.pagina_actual < self.total_paginas - 1:
            self.pagina_actual += 1
            self.cargar_pagina()

    def ir_a_pagina(self):
        if self.doc is None:
            return
        try:
            pagina = int(self.var_ir_pagina.get())
        except ValueError:
            messagebox.showwarning("Página no válida", "Introduce un número de página.")
            return
        if pagina < 1 or pagina > self.total_paginas:
            messagebox.showwarning("Página fuera de rango", f"Introduce una página entre 1 y {self.total_paginas}.")
            return
        self.pagina_actual = pagina - 1
        self.cargar_pagina()

    def girar_izquierda(self):
        if self.doc is None:
            return
        self.rotacion = (self.rotacion + 90) % 360
        self.cargar_pagina()

    def girar_derecha(self):
        if self.doc is None:
            return
        self.rotacion = (self.rotacion - 90) % 360
        self.cargar_pagina()

    def ajustar_plano_a_ventana(self):
        if self.img_original is None:
            return
        ancho_img, alto_img = self.img_original.size
        self.root.update_idletasks()
        ancho_canvas = max(400, self.canvas.winfo_width())
        alto_canvas = max(300, self.canvas.winfo_height())
        self.scale = min(ancho_canvas / ancho_img, alto_canvas / alto_img, 1.0)
        self.offset_x = 20
        self.offset_y = 20

    # ============================================================
    # DIBUJO OPTIMIZADO
    # ============================================================

    def dibujar(self):
        if self.img_original is None:
            return

        self.canvas.delete("all")
        cw = max(1, self.canvas.winfo_width())
        ch = max(1, self.canvas.winfo_height())
        iw, ih = self.img_original.size

        # Recorte visible en coordenadas imagen. Evita redimensionar el plano entero en cada zoom.
        x0 = max(0, int((-self.offset_x) / self.scale) - 2)
        y0 = max(0, int((-self.offset_y) / self.scale) - 2)
        x1 = min(iw, int((cw - self.offset_x) / self.scale) + 2)
        y1 = min(ih, int((ch - self.offset_y) / self.scale) + 2)

        if x1 > x0 and y1 > y0:
            rw = max(1, int((x1 - x0) * self.scale))
            rh = max(1, int((y1 - y0) * self.scale))
            resample = Image.Resampling.LANCZOS if self.scale < 1.0 else (Image.Resampling.BICUBIC if self.scale < 6.0 else Image.Resampling.NEAREST)

            # Si hay complemento de planta cargado, se dibuja primero el fondo WMS
            # y encima el PDF con los píxeles blancos transparentes.
            if self.fondo_planta_img is not None and self.img_pdf_transparente is not None:
                fondo_crop = self.fondo_planta_img.crop((x0, y0, x1, y1)).resize((rw, rh), resample)
                pdf_crop = self.img_pdf_transparente.crop((x0, y0, x1, y1)).resize((rw, rh), resample)
                compuesto = fondo_crop.convert("RGBA")
                compuesto.alpha_composite(pdf_crop.convert("RGBA"))
                self.img_tk = ImageTk.PhotoImage(compuesto)
            else:
                crop = self.img_original.crop((x0, y0, x1, y1)).resize((rw, rh), resample)
                self.img_tk = ImageTk.PhotoImage(crop)

            self.canvas.create_image(self.offset_x + x0 * self.scale, self.offset_y + y0 * self.scale, anchor=tk.NW, image=self.img_tk)

        self.dibujar_dxf_cargado()
        self.dibujar_puntos_y_lineas()
        self.dibujar_coord()
        self.dibujar_superficie()
        self.dibujar_poligonal()
        self.dibujar_angulo()

    def dibujar_puntos_y_lineas(self):
        if self.puntos["A"] and self.puntos["B"]:
            self.dibujar_segmento_puntos(self.puntos["A"], self.puntos["B"], "blue", "Distancia de calibración")

        for med in self.mediciones:
            self.dibujar_segmento_puntos(med["C"], med["D"], "red", f"{med['valor']:.2f} m")

        if self.puntos["C"] and self.puntos["D"]:
            self.dibujar_segmento_puntos(self.puntos["C"], self.puntos["D"], "red", "Medición")

        for nombre, punto in self.puntos.items():
            if punto is None:
                continue
            color = "blue" if nombre in ["A", "B"] else "red"
            x, y = self.img_a_canvas(*punto)
            self.canvas.create_oval(x - 5, y - 5, x + 5, y + 5, outline=color, width=2)
            self.canvas.create_text(x + 8, y - 8, text=nombre, fill=color, font=("Arial", 10, "bold"), anchor=tk.NW)

    def dibujar_segmento_puntos(self, p1, p2, color, rotulo):
        x1, y1 = self.img_a_canvas(*p1)
        x2, y2 = self.img_a_canvas(*p2)
        self.canvas.create_line(x1, y1, x2, y2, fill=color, width=2)
        self.canvas.create_oval(x1 - 4, y1 - 4, x1 + 4, y1 + 4, outline=color, width=2)
        self.canvas.create_oval(x2 - 4, y2 - 4, x2 + 4, y2 + 4, outline=color, width=2)
        self.canvas.create_text((x1 + x2) / 2 + 8, (y1 + y2) / 2 + 8, text=rotulo,
                                fill=color, font=("Arial", 10, "bold"), anchor=tk.NW)

    def dibujar_coord(self):
        # Durante la calibración se muestran P1/P2. Una vez aplicada,
        # se ocultan la línea morada y su rótulo para no ensuciar el plano.
        if self.coord_calibrada and not self.modo_coord:
            return
        puntos = []
        if self.coord_p1_img: puntos.append(("P1", self.coord_p1_img))
        if self.coord_p2_img: puntos.append(("P2", self.coord_p2_img))
        for nombre, punto in puntos:
            x, y = self.img_a_canvas(*punto)
            self.canvas.create_oval(x - 6, y - 6, x + 6, y + 6, outline="purple", width=2)
            self.canvas.create_text(x + 8, y - 8, text=nombre, fill="purple", font=("Arial", 10, "bold"), anchor=tk.NW)
        if self.coord_p1_img and self.coord_p2_img:
            x1, y1 = self.img_a_canvas(*self.coord_p1_img)
            x2, y2 = self.img_a_canvas(*self.coord_p2_img)
            self.canvas.create_line(x1, y1, x2, y2, fill="purple", width=2)
            self.canvas.create_text((x1 + x2) / 2 + 8, (y1 + y2) / 2 + 8, text="Calibración por coordenadas", fill="purple", font=("Arial", 10, "bold"), anchor=tk.NW)

    def dibujar_linea(self, p1, p2, color, rotulo):
        x1_img, y1_img = self.puntos[p1]
        x2_img, y2_img = self.puntos[p2]
        x1, y1 = self.img_a_canvas(x1_img, y1_img)
        x2, y2 = self.img_a_canvas(x2_img, y2_img)
        self.canvas.create_line(x1, y1, x2, y2, fill=color, width=2)
        self.canvas.create_text((x1 + x2) / 2 + 8, (y1 + y2) / 2 + 8, text=rotulo, fill=color, font=("Arial", 10, "bold"), anchor=tk.NW)

    def dibujar_superficie(self):
        for sup in self.superficies:
            self.dibujar_superficie_lista(sup["puntos"], etiqueta=f"{sup['area']:.2f} m² / {sup['perimetro']:.2f} m")

        if self.puntos_superficie:
            etiqueta = None
            if self.superficie_cerrada and len(self.puntos_superficie) >= 3:
                vals = self.calcular_superficie_para(self.puntos_superficie)
                if vals:
                    etiqueta = f"{vals[0]:.2f} m² / {vals[1]:.2f} m"
            self.dibujar_superficie_lista(self.puntos_superficie, etiqueta=etiqueta, cerrada=self.superficie_cerrada)

    def dibujar_superficie_lista(self, puntos, etiqueta=None, cerrada=True):
        if not puntos:
            return
        puntos_canvas = [self.img_a_canvas(x, y) for x, y in puntos]
        for i, (x, y) in enumerate(puntos_canvas):
            self.canvas.create_oval(x - 4, y - 4, x + 4, y + 4, outline="green", width=2)
            self.canvas.create_text(x + 6, y - 6, text=str(i + 1), fill="green", font=("Arial", 10, "bold"), anchor=tk.NW)
        for i in range(len(puntos_canvas) - 1):
            self.canvas.create_line(*puntos_canvas[i], *puntos_canvas[i + 1], fill="green", width=2)
        if cerrada and len(puntos_canvas) >= 3:
            self.canvas.create_line(*puntos_canvas[-1], *puntos_canvas[0], fill="green", width=2)
        if etiqueta and len(puntos_canvas) >= 3:
            cx = sum(p[0] for p in puntos_canvas) / len(puntos_canvas)
            cy = sum(p[1] for p in puntos_canvas) / len(puntos_canvas)
            self.canvas.create_text(cx, cy, text=etiqueta, fill="green", font=("Arial", 10, "bold"), anchor=tk.CENTER)

    def dibujar_poligonal(self):
        todas = self.poligonales[:]
        if self.puntos_poligonal:
            todas.append(self.puntos_poligonal)

        escala = self.factor_escala()
        for linea in todas:
            if not linea:
                continue
            puntos_canvas = [self.img_a_canvas(x, y) for x, y in linea]
            for i, (x, y) in enumerate(puntos_canvas):
                self.canvas.create_oval(x - 4, y - 4, x + 4, y + 4, outline="orange", width=2)
                self.canvas.create_text(x + 6, y - 6, text=str(i + 1), fill="orange", font=("Arial", 10, "bold"), anchor=tk.NW)
            for i in range(len(puntos_canvas) - 1):
                self.canvas.create_line(*puntos_canvas[i], *puntos_canvas[i + 1], fill="orange", width=2)
            if escala and len(linea) >= 2:
                lon = sum(math.hypot(linea[i+1][0]-linea[i][0], linea[i+1][1]-linea[i][1]) for i in range(len(linea)-1)) * escala
                xm, ym = puntos_canvas[len(puntos_canvas)//2]
                self.canvas.create_text(xm + 8, ym + 8, text=f"{lon:.2f} m", fill="orange", font=("Arial", 10, "bold"), anchor=tk.NW)

    def dibujar_angulo(self):
        for ang in self.angulos:
            self.dibujar_angulo_lista(ang["puntos"], ang["valor"])
        if self.puntos_angulo:
            for p in self.puntos_angulo:
                x, y = self.img_a_canvas(*p)
                self.canvas.create_oval(x - 4, y - 4, x + 4, y + 4, outline="#00A6D6", width=2)
            if len(self.puntos_angulo) == 3 and self.angulo_valor is not None:
                self.dibujar_angulo_lista(self.puntos_angulo, self.angulo_valor)
            elif len(self.puntos_angulo) >= 2:
                self.canvas.create_line(*self.img_a_canvas(*self.puntos_angulo[0]), *self.img_a_canvas(*self.puntos_angulo[1]), fill="#00A6D6", width=2)

    def dibujar_angulo_lista(self, puntos, valor):
        if len(puntos) != 3:
            return
        p1, v, p3 = puntos
        x1, y1 = self.img_a_canvas(*p1)
        xv, yv = self.img_a_canvas(*v)
        x3, y3 = self.img_a_canvas(*p3)
        self.canvas.create_line(xv, yv, x1, y1, fill="#00A6D6", width=2)
        self.canvas.create_line(xv, yv, x3, y3, fill="#00A6D6", width=2)
        self.canvas.create_oval(xv - 4, yv - 4, xv + 4, yv + 4, outline="#00A6D6", width=2)
        self.dibujar_arco_angulo_canvas((x1, y1), (xv, yv), (x3, y3), valor)

    def dibujar_arco_angulo_canvas(self, p1, v, p3, valor):
        x1, y1 = p1; xv, yv = v; x3, y3 = p3
        a1 = math.atan2(y1 - yv, x1 - xv)
        a2 = math.atan2(y3 - yv, x3 - xv)
        diff = (a2 - a1 + math.pi * 3) % (math.pi * 2) - math.pi
        r = min(45, max(18, min(math.hypot(x1 - xv, y1 - yv), math.hypot(x3 - xv, y3 - yv)) * 0.25))
        pts = []
        pasos = 24
        for i in range(pasos + 1):
            a = a1 + diff * i / pasos
            pts.append((xv + r * math.cos(a), yv + r * math.sin(a)))
        for i in range(len(pts)-1):
            self.canvas.create_line(*pts[i], *pts[i+1], fill="#00A6D6", width=2)
        mid = pts[len(pts)//2]
        self.canvas.create_text(mid[0] + 8, mid[1] + 8, text=f"{valor:.0f}°", fill="#00A6D6", font=("Arial", 10, "bold"), anchor=tk.NW)

    def activar_calibracion_distancia(self):
        self.modo_cal_dist = True
        self.modo_coord = False
        self.coord_click = 0
        self.estado_click = 0
        self.puntos = {"A": None, "B": None, "C": None, "D": None}
        self.frame_cal_coord.pack_forget()
        self.frame_cal_dist.pack(fill=tk.X, pady=(1, 0))
        self.cal_estado_var.set("Pinche A y B para calibrar")
        self.actualizar_estado_botones()
        self.dibujar()

    def activar_calibracion_coord(self):
        self.modo_coord = True
        self.modo_cal_dist = False
        self.coord_click = 0
        self.coord_p1_img = None
        self.coord_p2_img = None
        self.frame_cal_dist.pack_forget()
        self.frame_cal_coord.pack(fill=tk.X, pady=(1, 0))
        self.cal_estado_var.set("Pinche P1 y P2 para calibrar")
        self.actualizar_estado_botones()
        self.dibujar()

    def finalizar_calibracion_distancia(self):
        try:
            distancia_real = float(self.dist_calibracion_var.get().replace(",", "."))
        except ValueError:
            messagebox.showwarning("Distancia no válida", "Introduzca la distancia real A-B.")
            return
        ab_px = self.distancia_pixeles("A", "B")
        if not ab_px or ab_px == 0:
            return
        self.dist_calibrada = True
        self.coord_calibrada = False
        self.calibracion_activa = True
        self.calibracion_tipo = "distancia"
        self.modo_cal_dist = False
        self.estado_click = 2
        self.frame_cal_dist.pack_forget()
        self.frame_cal_coord.pack_forget()
        self.cal_estado_var.set(f"Calibrado por distancia\nEscala: {distancia_real / ab_px:.6f} m/px")
        self.actualizar_calculos()
        self.actualizar_estado_botones()
        self.actualizar_indicador_calibracion()

    def aplicar_calibracion_coord(self):
        if self.coord_p1_img is None or self.coord_p2_img is None:
            messagebox.showwarning("Faltan puntos", "Debe designar P1 y P2 en el plano.")
            return
        try:
            x1r = float(self.x1_var.get().replace(",", ".")); y1r = float(self.y1_var.get().replace(",", "."))
            x2r = float(self.x2_var.get().replace(",", ".")); y2r = float(self.y2_var.get().replace(",", "."))
        except ValueError:
            messagebox.showwarning("Coordenadas no válidas", "Introduzca coordenadas reales numéricas.")
            return
        x1i, y1i = self.coord_p1_img; x2i, y2i = self.coord_p2_img
        dx_img = x2i - x1i; dy_img = -(y2i - y1i)
        dx_real = x2r - x1r; dy_real = y2r - y1r
        dist_img = math.hypot(dx_img, dy_img); dist_real = math.hypot(dx_real, dy_real)
        if dist_img == 0 or dist_real == 0:
            messagebox.showwarning("Error", "Los puntos de calibración no pueden coincidir.")
            return
        ang_img = math.atan2(dy_img, dx_img); ang_real = math.atan2(dy_real, dx_real)
        self.coord_scale = dist_real / dist_img
        self.coord_rot = ang_real - ang_img
        self.coord_p1_real = (x1r, y1r); self.coord_p2_real = (x2r, y2r)
        self.coord_calibrada = True
        self.dist_calibrada = False
        self.calibracion_activa = True
        self.calibracion_tipo = "coordenadas"
        self.modo_coord = False
        self.estado_click = 2
        self.frame_cal_dist.pack_forget(); self.frame_cal_coord.pack_forget()
        self.cal_estado_var.set(f"Calibrado por coordenadas\nEscala: {self.coord_scale:.6f} m/px")
        self.actualizar_calculos(); self.actualizar_estado_botones(); self.actualizar_indicador_calibracion(); self.dibujar()

    def reiniciar_calibracion_total(self, redibujar=True):
        self.calibracion_activa = False; self.calibracion_tipo = None
        self.modo_cal_dist = False; self.modo_coord = False
        self.dist_calibrada = False; self.coord_calibrada = False
        self.estado_click = 0
        self.puntos = {"A": None, "B": None, "C": None, "D": None}
        self.mediciones = []
        self.dist_medida_var.set("")
        self.coord_click = 0; self.coord_p1_img = None; self.coord_p2_img = None
        self.coord_p1_real = None; self.coord_p2_real = None; self.coord_scale = None; self.coord_rot = None
        self.coord_result_var.set("")
        self.frame_cal_dist.pack_forget(); self.frame_cal_coord.pack_forget()
        self.cal_estado_var.set("Sin calibración")
        self.reiniciar_superficie(redibujar=False); self.reiniciar_poligonal(redibujar=False); self.reiniciar_angulo(redibujar=False)
        self.actualizar_estado_botones()
        self.actualizar_indicador_calibracion()
        if redibujar:
            self.dibujar()

    def pixel_a_coord(self, x_img, y_img):
        if not self.coord_calibrada:
            return None
        x1i, y1i = self.coord_p1_img; x1r, y1r = self.coord_p1_real
        dx = x_img - x1i; dy = -(y_img - y1i)
        c = math.cos(self.coord_rot); s = math.sin(self.coord_rot)
        xr = x1r + self.coord_scale * (c * dx - s * dy)
        yr = y1r + self.coord_scale * (s * dx + c * dy)
        return xr, yr

    def mostrar_coord_designada(self, x, y):
        coord = self.pixel_a_coord(x, y)
        if coord is None:
            return
        xr, yr = coord
        self.coord_result_var.set(f"X: {xr:.3f}\nY: {yr:.3f}")

    def factor_escala(self):
        if self.coord_calibrada and self.coord_scale:
            return self.coord_scale
        if self.dist_calibrada:
            try:
                distancia_real = float(self.dist_calibracion_var.get().replace(",", "."))
            except ValueError:
                return None
            ab_px = self.distancia_pixeles("A", "B")
            if not ab_px or ab_px == 0:
                return None
            return distancia_real / ab_px
        return None

    # ============================================================
    # EVENTOS
    # ============================================================

    def vincular_eventos(self):
        self.root.bind("<Escape>", self.deshacer_ultimo)
        self.canvas.bind("<Button-1>", self.click_izquierdo)
        self.canvas.bind("<B1-Motion>", self.arrastrar_vertice)
        self.canvas.bind("<ButtonRelease-1>", self.soltar_vertice)
        self.canvas.bind("<Motion>", self.mover_cursor)
        self.canvas.bind("<MouseWheel>", self.zoom)
        self.canvas.bind("<Button-4>", self.zoom)
        self.canvas.bind("<Button-5>", self.zoom)
        self.canvas.bind("<ButtonPress-3>", self.boton_derecho_press)
        self.canvas.bind("<B3-Motion>", self.mover_pan)
        self.canvas.bind("<ButtonPress-2>", self.boton_derecho_press)
        self.canvas.bind("<B2-Motion>", self.mover_pan)

    def click_izquierdo(self, event):
        if self.img_original is None:
            return
        if self.modo_borrar:
            self.borrar_elemento_en(event.x, event.y)
            return
        if self.editar_superficie:
            self.iniciar_edicion_superficie(event); return
        if self.editar_poligonal:
            self.iniciar_edicion_poligonal(event); return
        x, y = self.canvas_a_img(event.x, event.y)
        if not self.punto_valido(x, y):
            return
        x, y = self.aplicar_snap(x, y)
        self.guardar_estado()
        if self.coord_calibrada:
            self.mostrar_coord_designada(x, y)

        if self.modo_coord:
            if self.coord_click == 0:
                self.coord_p1_img = (x, y); self.coord_click = 1; self.cal_estado_var.set("P1 designado. Pinche P2.")
            else:
                self.coord_p2_img = (x, y); self.coord_click = 0; self.aplicar_calibracion_coord()
            self.dibujar(); return

        if self.modo_cal_dist:
            if self.estado_click == 0:
                self.puntos["A"] = (x, y); self.estado_click = 1; self.cal_estado_var.set("A designado. Pinche B.")
            elif self.estado_click == 1:
                x, y = self.aplicar_orto_desde(x, y, self.puntos["A"])
                self.puntos["B"] = (x, y); self.finalizar_calibracion_distancia()
            self.dibujar(); return

        if self.modo_angulo:
            # ORTO en los dos trazos del ángulo:
            # primer trazo: punto 1 -> vértice; segundo trazo: vértice -> punto 3
            if len(self.puntos_angulo) == 1:
                x, y = self.aplicar_orto_desde(x, y, self.puntos_angulo[0])
            elif len(self.puntos_angulo) == 2:
                x, y = self.aplicar_orto_desde(x, y, self.puntos_angulo[1])
            self.puntos_angulo.append((x, y))
            if len(self.puntos_angulo) == 3:
                self.calcular_angulo()
                if self.angulo_valor is not None:
                    self.angulos.append({"puntos": copy.deepcopy(self.puntos_angulo), "valor": self.angulo_valor})
                self.puntos_angulo = []
                self.angulo_valor = None
                # El modo ángulo permanece activo hasta desactivar el botón.
            self.dibujar(); self.actualizar_estado_botones(); return

        if self.modo_superficie:
            if self.superficie_cerrada:
                self.puntos_superficie = []; self.superficie_var.set(""); self.perimetro_var.set(""); self.superficie_cerrada = False
            if self.puntos_superficie:
                x, y = self.aplicar_orto_desde(x, y, self.puntos_superficie[-1])
            self.puntos_superficie.append((x, y)); self.dibujar(); return

        if self.modo_poligonal:
            if self.puntos_poligonal:
                x, y = self.aplicar_orto_desde(x, y, self.puntos_poligonal[-1])
            self.puntos_poligonal.append((x, y)); self.calcular_poligonal(); self.dibujar(); return

        if not self.calibracion_activa:
            return
        if self.estado_click == 2:
            self.puntos["C"] = (x, y); self.puntos["D"] = None; self.dist_medida_var.set(""); self.estado_click = 3
        elif self.estado_click == 3:
            x, y = self.aplicar_orto_desde(x, y, self.puntos["C"])
            self.puntos["D"] = (x, y)
            escala = self.factor_escala()
            if escala is not None and self.puntos["C"] is not None:
                valor = math.hypot(self.puntos["D"][0]-self.puntos["C"][0], self.puntos["D"][1]-self.puntos["C"][1]) * escala
                self.mediciones.append({"C": self.puntos["C"], "D": self.puntos["D"], "valor": valor})
                self.dist_medida_var.set(f"{valor:.2f} m")
            self.puntos["C"] = None
            self.puntos["D"] = None
            self.estado_click = 2
        self.canvas.delete("orto_preview"); self.dibujar(); self.actualizar_estado_botones()

    def mover_cursor(self, event):
        if self.img_original is None:
            return
        x, y = self.canvas_a_img(event.x, event.y)
        self.canvas.delete("orto_preview"); self.canvas.delete("superficie_preview"); self.canvas.delete("poligonal_preview"); self.canvas.delete("snap_preview"); self.canvas.delete("angulo_preview")
        if self.snap and self.punto_valido(x, y):
            radio_snap = self.obtener_radio_snap(); radio_canvas = max(3, radio_snap * self.scale)
            self.canvas.create_oval(event.x - radio_canvas, event.y - radio_canvas, event.x + radio_canvas, event.y + radio_canvas, outline="yellow", width=2, tags="snap_preview")
            sx, sy = self.aplicar_snap(x, y); xs, ys = self.img_a_canvas(sx, sy)
            self.canvas.create_oval(xs - 3, ys - 3, xs + 3, ys + 3, fill="yellow", outline="black", tags="snap_preview")
            x, y = sx, sy
        if self.coord_calibrada and self.punto_valido(x, y):
            self.mostrar_coord_designada(x, y)
        if self.modo_superficie and self.puntos_superficie and not self.superficie_cerrada:
            x, y = self.aplicar_orto_desde(x, y, self.puntos_superficie[-1])
        elif self.modo_poligonal and self.puntos_poligonal:
            x, y = self.aplicar_orto_desde(x, y, self.puntos_poligonal[-1])
        elif self.modo_cal_dist and self.estado_click == 1 and self.puntos["A"]:
            x, y = self.aplicar_orto_desde(x, y, self.puntos["A"])
        elif self.estado_click == 3 and self.puntos["C"]:
            x, y = self.aplicar_orto_desde(x, y, self.puntos["C"])
        self.estado.config(text=f"X: {x} px   Y: {y} px   |   Zoom: {self.scale * 100:.1f}%")
        if self.orto:
            if self.modo_cal_dist and self.estado_click == 1 and self.puntos["A"]:
                x0, y0 = self.img_a_canvas(*self.puntos["A"]); x1, y1 = self.img_a_canvas(x, y)
                self.canvas.create_line(x0, y0, x1, y1, fill="blue", width=2, dash=(5, 3), tags="orto_preview")
            elif self.estado_click == 3 and self.puntos["C"]:
                x0, y0 = self.img_a_canvas(*self.puntos["C"]); x1, y1 = self.img_a_canvas(x, y)
                self.canvas.create_line(x0, y0, x1, y1, fill="red", width=2, dash=(5, 3), tags="orto_preview")
        if self.modo_superficie and self.puntos_superficie and not self.superficie_cerrada:
            x0, y0 = self.img_a_canvas(*self.puntos_superficie[-1]); x1, y1 = self.img_a_canvas(x, y)
            self.canvas.create_line(x0, y0, x1, y1, fill="green", width=2, dash=(5, 3), tags="superficie_preview")
        if self.modo_poligonal and self.puntos_poligonal:
            x0, y0 = self.img_a_canvas(*self.puntos_poligonal[-1]); x1, y1 = self.img_a_canvas(x, y)
            self.canvas.create_line(x0, y0, x1, y1, fill="orange", width=2, dash=(5, 3), tags="poligonal_preview")
        if self.modo_angulo and self.puntos_angulo:
            base = self.puntos_angulo[-1]
            if len(self.puntos_angulo) == 1:
                x, y = self.aplicar_orto_desde(x, y, self.puntos_angulo[0])
                base = self.puntos_angulo[0]
            elif len(self.puntos_angulo) == 2:
                x, y = self.aplicar_orto_desde(x, y, self.puntos_angulo[1])
                base = self.puntos_angulo[1]
            x0, y0 = self.img_a_canvas(*base); x1, y1 = self.img_a_canvas(x, y)
            self.canvas.create_line(x0, y0, x1, y1, fill="#00A6D6", width=2, dash=(5, 3), tags="angulo_preview")

    def boton_derecho_press(self, event):
        if self.modo_superficie:
            self.cerrar_superficie()
        elif self.modo_poligonal:
            self.finalizar_poligonal()
        else:
            self.iniciar_pan(event)

    # ============================================================
    # EDICIÓN
    # ============================================================

    def iniciar_edicion_superficie(self, event):
        mejor = None
        mejor_dist = 14
        for idx_sup, sup in enumerate(self.superficies):
            for idx_p, punto in enumerate(sup["puntos"]):
                x, y = self.img_a_canvas(*punto)
                d = math.hypot(event.x - x, event.y - y)
                if d < mejor_dist:
                    mejor_dist = d
                    mejor = (idx_sup, idx_p)
        if mejor is not None:
            self.guardar_estado()
            self.vertice_arrastre = ("superficie", mejor)

    def iniciar_edicion_poligonal(self, event):
        mejor = None; mejor_dist = 14; todas = []
        for i, linea in enumerate(self.poligonales):
            todas.append(("cerrada", i, linea))
        if self.puntos_poligonal:
            todas.append(("actual", 0, self.puntos_poligonal))
        for tipo, idx_linea, linea in todas:
            for idx_punto, punto in enumerate(linea):
                x, y = self.img_a_canvas(*punto); d = math.hypot(event.x - x, event.y - y)
                if d < mejor_dist:
                    mejor_dist = d; mejor = (tipo, idx_linea, idx_punto)
        if mejor is not None:
            self.guardar_estado()
            self.vertice_arrastre = ("poligonal", mejor)

    def vertice_mas_cercano(self, x_canvas, y_canvas, puntos):
        mejor = None; mejor_dist = 14
        for i, punto in enumerate(puntos):
            x, y = self.img_a_canvas(*punto); d = math.hypot(x_canvas - x, y_canvas - y)
            if d < mejor_dist:
                mejor_dist = d; mejor = i
        return mejor

    def arrastrar_vertice(self, event):
        if self.vertice_arrastre is None:
            return
        x, y = self.canvas_a_img(event.x, event.y)
        if not self.punto_valido(x, y):
            return
        x, y = self.aplicar_snap(x, y)
        tipo, dato = self.vertice_arrastre
        if tipo == "superficie":
            idx_sup, idx_p = dato
            self.superficies[idx_sup]["puntos"][idx_p] = (x, y)
            vals = self.calcular_superficie_para(self.superficies[idx_sup]["puntos"])
            if vals:
                self.superficies[idx_sup]["area"], self.superficies[idx_sup]["perimetro"] = vals
                self.superficie_var.set(f"{vals[0]:.2f} m²")
                self.perimetro_var.set(f"{vals[1]:.2f} m")
        elif tipo == "poligonal":
            tipo_linea, idx_linea, idx_punto = dato
            if tipo_linea == "cerrada": self.poligonales[idx_linea][idx_punto] = (x, y)
            else: self.puntos_poligonal[idx_punto] = (x, y)
            self.calcular_poligonal()
        if self.coord_calibrada:
            self.mostrar_coord_designada(x, y)
        self.dibujar()

    def soltar_vertice(self, event):
        self.vertice_arrastre = None

    # ============================================================
    # GEOMETRÍA / SNAP
    # ============================================================

    def canvas_a_img(self, x_canvas, y_canvas):
        return (x_canvas - self.offset_x) / self.scale, (y_canvas - self.offset_y) / self.scale

    def img_a_canvas(self, x_img, y_img):
        return self.offset_x + x_img * self.scale, self.offset_y + y_img * self.scale

    def punto_valido(self, x, y):
        if self.img_original is None:
            return False
        ancho, alto = self.img_original.size
        return 0 <= x < ancho and 0 <= y < alto

    def obtener_radio_snap(self):
        try:
            radio = int(self.radio_snap_var.get())
        except ValueError:
            radio = 8
        return max(1, min(radio, 100))

    def aplicar_snap(self, x, y):
        if not self.snap or self.img_gris is None:
            return x, y

        radio = self.obtener_radio_snap()
        ancho, alto = self.img_gris.size
        cx = int(round(x))
        cy = int(round(y))
        x_min = max(0, cx - radio)
        x_max = min(ancho - 1, cx + radio)
        y_min = max(0, cy - radio)
        y_max = min(alto - 1, cy + radio)

        mejor = None
        mejor_score = -1e30
        local = max(2, min(6, radio // 2))

        for yy in range(y_min, y_max + 1):
            for xx in range(x_min, x_max + 1):
                dx = xx + 0.5 - x
                dy = yy + 0.5 - y
                d2 = dx * dx + dy * dy
                if d2 > radio * radio:
                    continue

                val = self.img_gris.getpixel((xx, yy))
                if val > 225:
                    continue

                densidad = 0.0
                centro_x = 0.0
                centro_y = 0.0
                peso_total = 0.0

                for y2 in range(max(0, yy - local), min(alto - 1, yy + local) + 1):
                    for x2 in range(max(0, xx - local), min(ancho - 1, xx + local) + 1):
                        v2 = self.img_gris.getpixel((x2, y2))
                        if v2 < 200:
                            dd = (x2 - xx) ** 2 + (y2 - yy) ** 2
                            peso = (255 - v2) / (1.0 + dd)
                            densidad += peso
                            centro_x += (x2 + 0.5) * peso
                            centro_y += (y2 + 0.5) * peso
                            peso_total += peso

                # Favorece densidad oscura pero penaliza claramente alejarse de la cruz.
                score = densidad * 6.0 + (255 - val) * 2.0 - d2 * 8.0
                if score > mejor_score:
                    if peso_total > 0:
                        mejor = (centro_x / peso_total, centro_y / peso_total)
                    else:
                        mejor = (xx + 0.5, yy + 0.5)
                    mejor_score = score

        return mejor if mejor is not None else (x, y)

    def aplicar_orto_desde(self, x, y, punto_base):
        if not self.orto or punto_base is None:
            return x, y
        x0, y0 = punto_base
        if abs(x - x0) >= abs(y - y0): y = y0
        else: x = x0
        return x, y

    # ============================================================
    # CÁLCULOS
    # ============================================================

    def distancia_pixeles(self, p1, p2):
        if self.puntos[p1] is None or self.puntos[p2] is None:
            return None
        x1, y1 = self.puntos[p1]; x2, y2 = self.puntos[p2]
        return math.hypot(x2 - x1, y2 - y1)

    def calcular_distancia(self):
        escala = self.factor_escala()
        if escala is None:
            self.dist_medida_var.set(""); return
        cd_px = self.distancia_pixeles("C", "D")
        if not cd_px:
            self.dist_medida_var.set(""); return
        self.dist_medida_var.set(f"{cd_px * escala:.2f} m")

    def calcular_superficie_para(self, puntos):
        if len(puntos) < 3:
            return None
        escala = self.factor_escala()
        if escala is None:
            return None
        suma = 0.0
        perimetro_px = 0.0
        for i in range(len(puntos)):
            x1, y1 = puntos[i]
            x2, y2 = puntos[(i + 1) % len(puntos)]
            suma += x1 * y2 - x2 * y1
            perimetro_px += math.hypot(x2 - x1, y2 - y1)
        area_px2 = abs(suma) / 2.0
        return area_px2 * (escala ** 2), perimetro_px * escala

    def calcular_superficie(self):
        puntos = self.puntos_superficie
        if not puntos and self.superficies:
            self.superficie_var.set(f"{self.superficies[-1]['area']:.2f} m²")
            self.perimetro_var.set(f"{self.superficies[-1]['perimetro']:.2f} m")
            return
        vals = self.calcular_superficie_para(puntos)
        if not vals:
            self.superficie_var.set(""); self.perimetro_var.set(""); return
        area, perimetro = vals
        self.superficie_var.set(f"{area:.2f} m²")
        self.perimetro_var.set(f"{perimetro:.2f} m")

    def calcular_poligonal(self):
        escala = self.factor_escala()
        if escala is None:
            self.poligonal_var.set(""); return
        longitud_px = 0.0
        todas = self.poligonales[:]
        if self.puntos_poligonal: todas.append(self.puntos_poligonal)
        for linea in todas:
            for i in range(len(linea) - 1):
                x1, y1 = linea[i]; x2, y2 = linea[i + 1]
                longitud_px += math.hypot(x2 - x1, y2 - y1)
        self.poligonal_var.set("" if longitud_px == 0 else f"{longitud_px * escala:.2f} m")

    def calcular_angulo(self):
        if len(self.puntos_angulo) != 3:
            self.angulo_var.set(""); self.angulo_valor = None; return
        p1, v, p3 = self.puntos_angulo
        v1 = (p1[0] - v[0], p1[1] - v[1])
        v2 = (p3[0] - v[0], p3[1] - v[1])
        n1 = math.hypot(*v1); n2 = math.hypot(*v2)
        if n1 == 0 or n2 == 0:
            self.angulo_var.set(""); self.angulo_valor = None; return
        cosang = max(-1.0, min(1.0, (v1[0] * v2[0] + v1[1] * v2[1]) / (n1 * n2)))
        self.angulo_valor = math.degrees(math.acos(cosang))
        self.angulo_var.set(f"{self.angulo_valor:.0f}°")

    def actualizar_calculos(self):
        self.calcular_distancia()
        if self.puntos_superficie or self.superficies: self.calcular_superficie()
        self.calcular_poligonal(); self.calcular_angulo(); self.actualizar_estado_botones()

    # ============================================================
    # BOTONES / MODOS
    # ============================================================

    def toggle_orto(self):
        self.orto = not self.orto
        self.btn_orto.config(text="ORTO ON" if self.orto else "ORTO OFF", relief=tk.SUNKEN if self.orto else tk.RAISED)

    def toggle_snap(self):
        self.snap = not self.snap
        self.btn_snap.config(text="SNAP ON" if self.snap else "SNAP OFF", relief=tk.SUNKEN if self.snap else tk.RAISED)

    def toggle_borrar(self):
        if not (self.mediciones or self.superficies or self.poligonales or self.angulos):
            return
        self.modo_borrar = not self.modo_borrar
        if self.modo_borrar:
            self.modo_superficie = False
            self.modo_poligonal = False
            self.modo_angulo = False
            self.editar_superficie = False
            self.editar_poligonal = False
            self.btn_superficie.config(text="Superficie OFF", relief=tk.RAISED)
            self.btn_poligonal.config(text="Poligonal OFF", relief=tk.RAISED)
            self.btn_angulo.config(text="Ángulo OFF", relief=tk.RAISED)
            self.btn_editar_superficie.config(text="Editar superficie OFF", relief=tk.RAISED)
            self.btn_editar_poligonal.config(text="Editar poligonal OFF", relief=tk.RAISED)
        self.btn_borrar.config(
            text="Borrar ON" if self.modo_borrar else "Borrar OFF",
            relief=tk.SUNKEN if self.modo_borrar else tk.RAISED
        )
        self.canvas.config(cursor="dotbox" if self.modo_borrar else "cross")
        self.actualizar_estado_botones()

    def desactivar_modos_dibujo(self):
        self.modo_superficie = False; self.modo_poligonal = False; self.modo_angulo = False; self.modo_borrar = False
        self.modo_borrar = False
        self.editar_superficie = False; self.editar_poligonal = False
        self.btn_superficie.config(text="Superficie OFF", relief=tk.RAISED)
        self.btn_poligonal.config(text="Poligonal OFF", relief=tk.RAISED)
        self.btn_angulo.config(text="Ángulo OFF", relief=tk.RAISED)
        if hasattr(self, "btn_borrar"):
            self.btn_borrar.config(text="Borrar OFF", relief=tk.RAISED)
        self.btn_editar_superficie.config(text="Editar superficie OFF", relief=tk.RAISED)
        self.btn_editar_poligonal.config(text="Editar poligonal OFF", relief=tk.RAISED)
        self.actualizar_estado_botones()

    def toggle_superficie(self):
        if self.factor_escala() is None:
            messagebox.showwarning("Calibración necesaria", "Primero debe definir una calibración."); return
        if self.modo_poligonal or self.editar_poligonal or self.modo_coord or self.modo_cal_dist or self.modo_angulo:
            messagebox.showwarning("Modo activo", "Desactive primero el otro modo."); return
        self.modo_superficie = not self.modo_superficie
        self.editar_superficie = False
        self.btn_editar_superficie.config(text="Editar superficie OFF", relief=tk.RAISED)
        self.btn_superficie.config(text="Superficie ON" if self.modo_superficie else "Superficie OFF", relief=tk.SUNKEN if self.modo_superficie else tk.RAISED)
        self.actualizar_estado_botones()

    def toggle_editar_superficie(self):
        if not self.superficies: return
        if self.modo_superficie:
            self.modo_superficie = False; self.btn_superficie.config(text="Superficie OFF", relief=tk.RAISED)
        self.editar_superficie = not self.editar_superficie
        self.btn_editar_superficie.config(text="Editar superficie ON" if self.editar_superficie else "Editar superficie OFF", relief=tk.SUNKEN if self.editar_superficie else tk.RAISED)
        self.editar_poligonal = False
        self.btn_editar_poligonal.config(text="Editar poligonal OFF", relief=tk.RAISED)
        self.actualizar_estado_botones()

    def toggle_poligonal(self):
        if self.factor_escala() is None:
            messagebox.showwarning("Calibración necesaria", "Primero debe definir una calibración."); return
        if self.modo_superficie or self.editar_superficie or self.modo_coord or self.modo_cal_dist or self.modo_angulo:
            messagebox.showwarning("Modo activo", "Desactive primero el otro modo."); return
        self.modo_poligonal = not self.modo_poligonal
        self.editar_poligonal = False
        self.btn_editar_poligonal.config(text="Editar poligonal OFF", relief=tk.RAISED)
        self.btn_poligonal.config(text="Poligonal ON" if self.modo_poligonal else "Poligonal OFF", relief=tk.SUNKEN if self.modo_poligonal else tk.RAISED)
        self.actualizar_estado_botones()

    def toggle_editar_poligonal(self):
        if not self.poligonales and not self.puntos_poligonal: return
        if self.modo_poligonal: self.finalizar_poligonal()
        self.editar_poligonal = not self.editar_poligonal
        self.btn_editar_poligonal.config(text="Editar poligonal ON" if self.editar_poligonal else "Editar poligonal OFF", relief=tk.SUNKEN if self.editar_poligonal else tk.RAISED)
        self.editar_superficie = False
        self.btn_editar_superficie.config(text="Editar superficie OFF", relief=tk.RAISED)
        self.actualizar_estado_botones()

    def toggle_angulo(self):
        if self.factor_escala() is None:
            messagebox.showwarning("Calibración necesaria", "Primero debe definir una calibración."); return
        if self.modo_superficie or self.modo_poligonal or self.editar_superficie or self.editar_poligonal or self.modo_coord or self.modo_cal_dist:
            messagebox.showwarning("Modo activo", "Desactive primero el otro modo."); return

        self.modo_angulo = not self.modo_angulo

        # Al activar, empezamos una medición angular limpia.
        # Al desactivar, se limpia cualquier ángulo parcial para que no bloquee otros modos.
        self.puntos_angulo = []
        self.angulo_valor = None
        self.angulo_var.set("")

        self.btn_angulo.config(
            text="Ángulo ON" if self.modo_angulo else "Ángulo OFF",
            relief=tk.SUNKEN if self.modo_angulo else tk.RAISED
        )
        self.actualizar_estado_botones()
        self.dibujar()

    def reiniciar_angulo(self, redibujar=True):
        self.puntos_angulo = []; self.angulo_valor = None; self.angulos = []; self.angulo_var.set(""); self.modo_angulo = False
        if hasattr(self, "btn_angulo"):
            self.btn_angulo.config(text="Ángulo OFF", relief=tk.RAISED)
        if hasattr(self, "btn_borrar"):
            self.btn_borrar.config(text="Borrar OFF", relief=tk.RAISED)
        if redibujar: self.dibujar()

    def cerrar_superficie(self):
        if len(self.puntos_superficie) < 3: return
        self.guardar_estado()
        vals = self.calcular_superficie_para(self.puntos_superficie)
        if vals:
            area, perimetro = vals
            self.superficies.append({"puntos": copy.deepcopy(self.puntos_superficie), "area": area, "perimetro": perimetro})
            self.superficie_var.set(f"{area:.2f} m²")
            self.perimetro_var.set(f"{perimetro:.2f} m")
        self.puntos_superficie = []
        self.superficie_cerrada = False
        self.dibujar(); self.actualizar_estado_botones()

    def finalizar_poligonal(self):
        if len(self.puntos_poligonal) >= 2:
            self.guardar_estado()
            self.poligonales.append(self.puntos_poligonal[:]); self.puntos_poligonal = []
            self.modo_poligonal = False
            self.btn_poligonal.config(text="Poligonal OFF", relief=tk.RAISED)
            self.calcular_poligonal(); self.actualizar_estado_botones(); self.dibujar()

    def reiniciar_superficie(self, redibujar=True):
        self.puntos_superficie = []; self.superficie_cerrada = False; self.superficies = []; self.superficie_var.set(""); self.perimetro_var.set("")
        self.editar_superficie = False
        if hasattr(self, "btn_editar_superficie"):
            self.btn_editar_superficie.config(text="Editar superficie OFF", relief=tk.RAISED, state=tk.DISABLED)
        if redibujar: self.dibujar()

    def reiniciar_poligonal(self, redibujar=True):
        self.puntos_poligonal = []; self.poligonales = []; self.poligonal_var.set(""); self.editar_poligonal = False
        if hasattr(self, "btn_editar_poligonal"):
            self.btn_editar_poligonal.config(text="Editar poligonal OFF", relief=tk.RAISED, state=tk.DISABLED)
        if redibujar: self.dibujar()

    def actualizar_estado_botones(self):
        calibrado = self.factor_escala() is not None
        self.actualizar_indicador_calibracion()
        self.actualizar_indicador_modo()

        widgets = [
            self.btn_superficie, self.btn_reiniciar_superficie,
            self.btn_poligonal, self.btn_reiniciar_poligonal,
            self.btn_editar_superficie, self.btn_editar_poligonal,
            self.btn_angulo, self.btn_reset_angulo, self.btn_borrar
        ]

        if not calibrado:
            for w in widgets:
                w.config(state=tk.DISABLED)
            return

        en_calibracion = self.modo_cal_dist or self.modo_coord
        hay_elementos = bool(self.mediciones or self.superficies or self.poligonales or self.angulos)

        # Botones de reset disponibles con calibración, salvo durante calibración activa.
        self.btn_reiniciar_superficie.config(state=tk.NORMAL if not en_calibracion else tk.DISABLED)
        self.btn_reiniciar_poligonal.config(state=tk.NORMAL if not en_calibracion else tk.DISABLED)
        self.btn_reset_angulo.config(state=tk.NORMAL if not en_calibracion else tk.DISABLED)

        # Cada modo activo conserva su propio botón habilitado para poder desactivarlo.
        self.btn_superficie.config(
            state=tk.NORMAL if (not en_calibracion and not self.modo_poligonal and not self.editar_poligonal and not self.modo_angulo and not self.modo_borrar) else tk.DISABLED
        )
        if self.modo_superficie:
            self.btn_superficie.config(state=tk.NORMAL)

        self.btn_poligonal.config(
            state=tk.NORMAL if (not en_calibracion and not self.modo_superficie and not self.editar_superficie and not self.modo_angulo and not self.modo_borrar) else tk.DISABLED
        )
        if self.modo_poligonal:
            self.btn_poligonal.config(state=tk.NORMAL)

        self.btn_angulo.config(
            state=tk.NORMAL if (not en_calibracion and not self.modo_superficie and not self.modo_poligonal and not self.editar_superficie and not self.editar_poligonal and not self.modo_borrar) else tk.DISABLED
        )
        if self.modo_angulo:
            self.btn_angulo.config(state=tk.NORMAL)

        self.btn_editar_superficie.config(
            state=tk.NORMAL if (self.superficies and not en_calibracion and not self.modo_poligonal and not self.modo_angulo and not self.modo_borrar) else tk.DISABLED
        )
        if self.editar_superficie:
            self.btn_editar_superficie.config(state=tk.NORMAL)

        self.btn_editar_poligonal.config(
            state=tk.NORMAL if ((self.poligonales or self.puntos_poligonal) and not en_calibracion and not self.modo_superficie and not self.modo_angulo and not self.modo_borrar) else tk.DISABLED
        )
        if self.editar_poligonal:
            self.btn_editar_poligonal.config(state=tk.NORMAL)

        self.btn_borrar.config(
            state=tk.NORMAL if (hay_elementos and not en_calibracion and not self.modo_superficie and not self.modo_poligonal and not self.modo_angulo and not self.editar_superficie and not self.editar_poligonal) else tk.DISABLED
        )
        if self.modo_borrar:
            self.btn_borrar.config(state=tk.NORMAL)
        self.actualizar_menu_complementos()


    # ============================================================
    # COMPLEMENTOS DE PLANTA: PNOA / WORLD IMAGERY
    # ============================================================

    def comprobar_calibracion_coord_para_complementos(self):
        if self.img_original is None:
            messagebox.showwarning("Complementos de planta", "Primero debe abrir un PDF o un DXF georreferenciado.")
            return False
        if not (self.coord_calibrada and self.coord_p1_img and self.coord_p2_img and self.coord_p1_real and self.coord_p2_real):
            messagebox.showwarning(
                "Complementos de planta",
                "Para cargar PNOA o World Imagery es necesaria una calibración por coordenadas o un DXF en coordenadas."
            )
            return False
        return True


    def cargar_world_imagery(self):
        """Carga Esri World Imagery como fondo global. Requiere calibración por coordenadas o DXF georreferenciado."""
        if not self.comprobar_calibracion_coord_para_complementos():
            return
        self.cargar_arcgis_world_imagery()

    def cargar_arcgis_world_imagery(self):
        try:
            bbox = self.bbox_real_del_pdf()
            if bbox is None:
                raise ValueError("No se pudo calcular la envolvente de coordenadas del plano/DXF.")

            iw, ih = self.img_original.size
            max_wms = 4096
            if iw >= ih:
                sw = max_wms
                sh = max(256, int(max_wms * ih / iw))
            else:
                sh = max_wms
                sw = max(256, int(max_wms * iw / ih))

            minx, miny, maxx, maxy = bbox
            epsg = self.complementos_crs.split(":")[-1]

            params = {
                "bbox": f"{minx},{miny},{maxx},{maxy}",
                "bboxSR": epsg,
                "imageSR": epsg,
                "size": f"{sw},{sh}",
                "format": "jpgpng",
                "transparent": "false",
                "f": "image"
            }

            url = "https://services.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/export"
            full_url = url + "?" + urllib.parse.urlencode(params)

            self.estado.config(text="Cargando fondo World Imagery...")
            self.root.update_idletasks()

            req = urllib.request.Request(full_url, headers={"User-Agent": "MIDEPLANO3/1.0"})
            with urllib.request.urlopen(req, timeout=60) as r:
                data = r.read()
                content_type = r.headers.get("Content-Type", "").lower()

            cabecera = data[:100].lstrip().lower()
            if cabecera.startswith(b"<") or "json" in content_type or "text" in content_type:
                msg = data[:500].decode("utf-8", errors="ignore")
                raise ValueError(f"El servicio no devolvió imagen. Respuesta inicial:\n{msg}")

            fuente = Image.open(io.BytesIO(data)).convert("RGB")
            if fuente.size[0] < 10 or fuente.size[1] < 10:
                raise ValueError("El servidor no devolvió una imagen válida.")

            coeff = self.coeficientes_pdf_a_wms(bbox, fuente.size[0], fuente.size[1])
            fondo = fuente.transform(self.img_original.size, Image.Transform.AFFINE, coeff, resample=Image.Resampling.BICUBIC)

            self.fondo_planta_img = fondo.convert("RGB")
            self.fondo_planta_tipo = "World Imagery"
            # Si hay PDF, se hace transparente; si el fondo es DXF puro, se deja como vector sobre imagen.
            self.img_pdf_transparente = self.hacer_blanco_transparente(self.img_original)
            self.actualizar_menu_complementos()
            self.dibujar()
            self.estado.config(text="Fondo World Imagery cargado.")

        except Exception as e:
            messagebox.showerror(
                "Error al cargar World Imagery",
                "No se pudo cargar World Imagery.\n\n"
                f"Compruebe conexión a internet, CRS ({self.complementos_crs}) y extensión del plano/DXF.\n\n{e}"
            )
            self.estado.config(text="Error cargando World Imagery.")

    def coord_a_pixel(self, xr, yr):
        """Transforma coordenadas reales a coordenadas imagen usando la calibración actual."""
        if not self.coord_calibrada or self.coord_scale in (None, 0) or self.coord_rot is None:
            return None
        x1i, y1i = self.coord_p1_img
        x1r, y1r = self.coord_p1_real
        dxr = xr - x1r
        dyr = yr - y1r
        c = math.cos(self.coord_rot)
        s = math.sin(self.coord_rot)
        # Inversa de la similitud usada en pixel_a_coord:
        # [dx;dy] = (1/scale) * R(-rot) * [dX;dY]
        dx = (c * dxr + s * dyr) / self.coord_scale
        dy = (-s * dxr + c * dyr) / self.coord_scale
        x_img = x1i + dx
        y_img = y1i - dy
        return x_img, y_img

    def elegir_sistema_dxf(self):
        """Pregunta el sistema del DXF. Devuelve 'ETRS89' o 'ED50'."""
        resp = messagebox.askyesno(
            "Sistema de coordenadas del DXF",
            "¿El DXF está en ETRS89?\n\n"
            "Sí = ETRS89 / EPSG:25830\n"
            "No = ED50 / EPSG:23030"
        )
        return "ETRS89" if resp else "ED50"

    def abrir_dxf(self):
        if ezdxf is None:
            messagebox.showerror(
                "ezdxf no instalado",
                "Para abrir DXF debe instalar ezdxf:\n\npython -m pip install ezdxf"
            )
            return

        ruta = filedialog.askopenfilename(
            title="Abrir DXF",
            filetypes=[("Archivos DXF", "*.dxf")]
        )
        if not ruta:
            return

        try:
            sistema = self.elegir_sistema_dxf()
            self.dxf_sistema = sistema
            self.complementos_crs = "EPSG:23030" if sistema == "ED50" else "EPSG:25830"
            self.coord_sistema = sistema
            if hasattr(self, "btn_sistema_coord"):
                self.btn_sistema_coord.config(text=f"Sistema: {self.coord_sistema}")

            doc_dxf = ezdxf.readfile(ruta)
            msp = doc_dxf.modelspace()

            entidades_real = []
            xs, ys = [], []

            def add_point(p):
                xs.append(float(p[0]))
                ys.append(float(p[1]))

            for e in msp:
                tipo = e.dxftype()
                try:
                    color = getattr(e.dxf, "color", 7)
                except Exception:
                    color = 7
                layer = getattr(e.dxf, "layer", "0")

                if tipo == "LINE":
                    p1 = (float(e.dxf.start.x), float(e.dxf.start.y))
                    p2 = (float(e.dxf.end.x), float(e.dxf.end.y))
                    entidades_real.append({"tipo": "LINE", "pts": [p1, p2], "layer": layer, "color": color})
                    add_point(p1); add_point(p2)

                elif tipo == "LWPOLYLINE":
                    pts = [(float(p[0]), float(p[1])) for p in e.get_points("xy")]
                    if len(pts) >= 2:
                        entidades_real.append({"tipo": "POLYLINE", "pts": pts, "cerrada": bool(e.closed), "layer": layer, "color": color})
                        for p in pts: add_point(p)

                elif tipo == "POLYLINE":
                    pts = [(float(v.dxf.location.x), float(v.dxf.location.y)) for v in e.vertices]
                    if len(pts) >= 2:
                        entidades_real.append({"tipo": "POLYLINE", "pts": pts, "cerrada": bool(e.is_closed), "layer": layer, "color": color})
                        for p in pts: add_point(p)

                elif tipo == "CIRCLE":
                    c = (float(e.dxf.center.x), float(e.dxf.center.y))
                    r = float(e.dxf.radius)
                    # Aproximación poligonal
                    pts = [(c[0] + r * math.cos(2*math.pi*i/72), c[1] + r * math.sin(2*math.pi*i/72)) for i in range(72)]
                    entidades_real.append({"tipo": "POLYLINE", "pts": pts, "cerrada": True, "layer": layer, "color": color})
                    add_point((c[0]-r, c[1]-r)); add_point((c[0]+r, c[1]+r))

                elif tipo == "ARC":
                    c = (float(e.dxf.center.x), float(e.dxf.center.y))
                    r = float(e.dxf.radius)
                    a1 = math.radians(float(e.dxf.start_angle))
                    a2 = math.radians(float(e.dxf.end_angle))
                    if a2 < a1:
                        a2 += 2 * math.pi
                    pasos = max(8, int(abs(a2-a1) / (math.pi/36)))
                    pts = [(c[0] + r * math.cos(a1 + (a2-a1)*i/pasos),
                            c[1] + r * math.sin(a1 + (a2-a1)*i/pasos)) for i in range(pasos+1)]
                    entidades_real.append({"tipo": "POLYLINE", "pts": pts, "cerrada": False, "layer": layer, "color": color})
                    for p in pts: add_point(p)

            if not entidades_real or not xs or not ys:
                messagebox.showwarning("DXF vacío", "No se encontraron entidades LINE/POLYLINE/CIRCLE/ARC útiles en el DXF.")
                return

            xmin, xmax = min(xs), max(xs)
            ymin, ymax = min(ys), max(ys)
            if xmax == xmin or ymax == ymin:
                messagebox.showwarning("DXF no válido", "La extensión del DXF no es válida.")
                return

            self.ruta_dxf_actual = ruta
            self.dxf_bbox_real = (xmin, ymin, xmax, ymax)

            # Si ya hay una imagen/calibración por coordenadas, el DXF se superpone a esa calibración.
            # Si no hay PDF/calibración, se crea una hoja blanca virtual y se calibra automáticamente al DXF.
            if self.img_original is None or not self.coord_calibrada:
                margen = 200
                ancho = 5000
                alto = max(1200, int(ancho * (ymax - ymin) / (xmax - xmin)))
                self.img_original = Image.new("RGB", (ancho + 2*margen, alto + 2*margen), "white")
                self.img_gris = self.img_original.convert("L")
                self.img_pdf_transparente = self.hacer_blanco_transparente(self.img_original)
                self.doc = None
                self.total_paginas = 1
                self.pagina_actual = 0
                self.var_pagina.set("DXF")
                self.var_ir_pagina.set("")
                self.root.title(f"MIDEPLANO3 - {ruta}")

                escala_real_px = (xmax - xmin) / ancho
                self.coord_p1_img = (margen, alto + margen)
                self.coord_p2_img = (margen + ancho, alto + margen)
                self.coord_p1_real = (xmin, ymin)
                self.coord_p2_real = (xmax, ymin)
                self.coord_scale = escala_real_px
                self.coord_rot = 0.0
                self.coord_calibrada = True
                self.dist_calibrada = False
                self.calibracion_activa = True
                self.calibracion_tipo = "dxf"
                self.estado_click = 2
                self.cal_estado_var.set(f"DXF en coordenadas ({sistema})\nEscala: {self.coord_scale:.6f} ud/px")
                self.ajustar_plano_a_ventana()

            entidades_img = []
            for ent in entidades_real:
                pts_img = []
                for xr, yr in ent["pts"]:
                    p = self.coord_a_pixel(xr, yr)
                    if p is not None:
                        pts_img.append(p)
                if len(pts_img) >= 2:
                    ent2 = dict(ent)
                    ent2["pts_img"] = pts_img
                    entidades_img.append(ent2)

            self.dxf_entidades = entidades_img
            self.dxf_cargado = True

            self.actualizar_estado_botones()
            self.actualizar_indicador_calibracion()
            self.actualizar_menu_complementos()
            self.dibujar()
            self.estado.config(text=f"DXF cargado: {os.path.basename(ruta)}")

        except Exception as e:
            messagebox.showerror("Error al abrir DXF", f"No se pudo abrir el DXF:\n\n{e}")

    def quitar_dxf_cargado(self):
        if not self.dxf_cargado:
            messagebox.showinfo("DXF", "No hay ningún DXF cargado.")
            return
        self.dxf_cargado = False
        self.ruta_dxf_actual = None
        self.dxf_entidades = []
        self.dxf_bbox_real = None

        # Si el DXF era el único soporte abierto, se limpia también el fondo virtual.
        if self.doc is None and self.ruta_pdf_actual is None:
            self.img_original = None
            self.img_gris = None
            self.img_pdf_transparente = None
            self.fondo_planta_img = None
            self.fondo_planta_tipo = None
            self.coord_calibrada = False
            self.calibracion_activa = False
            self.coord_scale = None
            self.coord_rot = None
            self.canvas.delete("all")
            self.var_pagina.set("- / -")
            self.cal_estado_var.set("Sin calibración")
        self.actualizar_estado_botones()
        self.actualizar_indicador_calibracion()
        self.actualizar_menu_complementos()
        self.dibujar()
        self.estado.config(text="DXF cargado eliminado.")

    def dibujar_dxf_cargado(self):
        if not self.dxf_cargado or not self.dxf_entidades:
            return

        color_map = {
            1: "red", 2: "yellow", 3: "green", 4: "cyan", 5: "blue",
            6: "magenta", 7: "black", 8: "gray", 9: "gray"
        }

        for ent in self.dxf_entidades:
            pts = [self.img_a_canvas(x, y) for x, y in ent.get("pts_img", [])]
            if len(pts) < 2:
                continue
            color = color_map.get(int(ent.get("color", 7)) if str(ent.get("color", 7)).isdigit() else 7, "black")
            for i in range(len(pts)-1):
                self.canvas.create_line(*pts[i], *pts[i+1], fill=color, width=1)
            if ent.get("cerrada") and len(pts) > 2:
                self.canvas.create_line(*pts[-1], *pts[0], fill=color, width=1)


    def cargar_pnoa(self):
        if not self.comprobar_calibracion_coord_para_complementos():
            return
        self.cargar_wms_fondo(
            tipo="PNOA",
            url="https://www.ign.es/wms-inspire/pnoa-ma",
            layer="OI.OrthoimageCoverage",
            formato="image/jpeg"
        )

    def quitar_fondo_complemento(self):
        self.fondo_planta_img = None
        self.fondo_planta_tipo = None
        self.img_pdf_transparente = None
        self.actualizar_menu_complementos()
        self.dibujar()
        self.estado.config(text="Fondo de complemento eliminado.")

    def bbox_real_del_pdf(self):
        """Devuelve la envolvente real de la imagen renderizada según la calibración por coordenadas."""
        iw, ih = self.img_original.size
        puntos = [
            self.pixel_a_coord(0, 0),
            self.pixel_a_coord(iw, 0),
            self.pixel_a_coord(iw, ih),
            self.pixel_a_coord(0, ih),
        ]
        if any(p is None for p in puntos):
            return None
        xs = [p[0] for p in puntos]
        ys = [p[1] for p in puntos]
        return min(xs), min(ys), max(xs), max(ys)

    def coeficientes_pdf_a_wms(self, bbox, sw, sh):
        """Coeficientes afines para Image.transform: salida píxel PDF -> entrada píxel WMS."""
        minx, miny, maxx, maxy = bbox
        rx = maxx - minx
        ry = maxy - miny
        if rx == 0 or ry == 0:
            raise ValueError("La envolvente de coordenadas no es válida.")

        x1i, y1i = self.coord_p1_img
        x1r, y1r = self.coord_p1_real
        escala = self.coord_scale
        c = math.cos(self.coord_rot)
        s = math.sin(self.coord_rot)

        # X = A*x + B*y + C
        A = escala * c
        B = escala * s
        C = x1r - escala * c * x1i - escala * s * y1i

        # Y = D*x + E*y + F
        D = escala * s
        E = -escala * c
        F = y1r - escala * s * x1i + escala * c * y1i

        # u = sw/rx * (X - minx)
        au = sw / rx * A
        bu = sw / rx * B
        cu = sw / rx * (C - minx)

        # v = sh/ry * (maxy - Y)
        av = -sh / ry * D
        bv = -sh / ry * E
        cv = sh / ry * (maxy - F)

        return au, bu, cu, av, bv, cv

    def hacer_blanco_transparente(self, img_rgb):
        """Hace transparentes los píxeles blancos o casi blancos del PDF."""
        rgba = img_rgb.convert("RGBA")
        gris = img_rgb.convert("L")
        mascara = gris.point(lambda p: 0 if p >= 245 else 255)
        rgba.putalpha(mascara)
        return rgba

    def cargar_wms_fondo(self, tipo, url, layer, formato="image/png"):
        try:
            bbox = self.bbox_real_del_pdf()
            if bbox is None:
                raise ValueError("No se pudo calcular la envolvente de coordenadas del plano.")

            iw, ih = self.img_original.size
            # Tamaño de petición WMS limitado para evitar respuestas gigantes, después se ajusta por transformación afín.
            max_wms = 4096
            if iw >= ih:
                sw = max_wms
                sh = max(256, int(max_wms * ih / iw))
            else:
                sh = max_wms
                sw = max(256, int(max_wms * iw / ih))

            minx, miny, maxx, maxy = bbox
            params = {
                "SERVICE": "WMS",
                "VERSION": "1.3.0",
                "REQUEST": "GetMap",
                "LAYERS": layer,
                "STYLES": "",
                "FORMAT": formato,
                "TRANSPARENT": "TRUE" if formato.lower().endswith("png") else "FALSE",
                "CRS": self.complementos_crs,
                "BBOX": f"{minx},{miny},{maxx},{maxy}",
                "WIDTH": str(sw),
                "HEIGHT": str(sh),
            }
            full_url = url + "?" + urllib.parse.urlencode(params)
            self.estado.config(text=f"Cargando fondo {tipo}...")
            self.root.update_idletasks()

            req = urllib.request.Request(full_url, headers={"User-Agent": "MIDEPLANO3/1.0"})
            with urllib.request.urlopen(req, timeout=45) as r:
                data = r.read()

            fuente = Image.open(io.BytesIO(data)).convert("RGB")
            if fuente.size[0] < 10 or fuente.size[1] < 10:
                raise ValueError("El servidor WMS no devolvió una imagen válida.")

            coeff = self.coeficientes_pdf_a_wms(bbox, fuente.size[0], fuente.size[1])
            fondo = fuente.transform(self.img_original.size, Image.Transform.AFFINE, coeff, resample=Image.Resampling.BICUBIC)

            self.fondo_planta_img = fondo.convert("RGB")
            self.fondo_planta_tipo = tipo
            self.img_pdf_transparente = self.hacer_blanco_transparente(self.img_original)
            self.actualizar_menu_complementos()
            self.dibujar()
            self.estado.config(text=f"Fondo {tipo} cargado. Los blancos del PDF se muestran transparentes.")

        except Exception as e:
            messagebox.showerror(
                "Error al cargar complemento",
                f"No se pudo cargar {tipo}.\n\n"
                f"Compruebe conexión a internet, CRS de coordenadas ({self.complementos_crs}) y cobertura del servicio.\n\n{e}"
            )
            self.estado.config(text=f"Error cargando fondo {tipo}.")

    # ============================================================
    # PAN / ZOOM MEJORADO
    # ============================================================

    def iniciar_pan(self, event):
        self.pan_inicio_x = event.x; self.pan_inicio_y = event.y

    def mover_pan(self, event):
        if self.modo_superficie or self.modo_poligonal:
            return
        dx = event.x - self.pan_inicio_x; dy = event.y - self.pan_inicio_y
        self.offset_x += dx; self.offset_y += dy
        self.pan_inicio_x = event.x; self.pan_inicio_y = event.y
        self.dibujar()

    def zoom(self, event):
        if self.img_original is None:
            return
        x_mouse = event.x; y_mouse = event.y
        x_img_antes = (x_mouse - self.offset_x) / self.scale
        y_img_antes = (y_mouse - self.offset_y) / self.scale
        if getattr(event, "num", None) == 4 or getattr(event, "delta", 0) > 0:
            factor = 1.25
        else:
            factor = 1 / 1.25
        self.scale *= factor
        self.scale = max(0.02, min(self.scale, 160.0))
        self.offset_x = x_mouse - x_img_antes * self.scale
        self.offset_y = y_mouse - y_img_antes * self.scale
        self.dibujar()


    # ============================================================
    # BORRADO SELECTIVO
    # ============================================================

    def distancia_punto_segmento_canvas(self, px, py, p1_img, p2_img):
        x1, y1 = self.img_a_canvas(*p1_img)
        x2, y2 = self.img_a_canvas(*p2_img)
        dx = x2 - x1
        dy = y2 - y1
        if dx == 0 and dy == 0:
            return math.hypot(px - x1, py - y1)
        t = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / (dx * dx + dy * dy)))
        qx = x1 + t * dx
        qy = y1 + t * dy
        return math.hypot(px - qx, py - qy)

    def punto_en_poligono_canvas(self, px, py, puntos_img):
        if len(puntos_img) < 3:
            return False
        pts = [self.img_a_canvas(*p) for p in puntos_img]
        inside = False
        j = len(pts) - 1
        for i in range(len(pts)):
            xi, yi = pts[i]
            xj, yj = pts[j]
            if ((yi > py) != (yj > py)) and (px < (xj - xi) * (py - yi) / ((yj - yi) or 1e-9) + xi):
                inside = not inside
            j = i
        return inside

    def distancia_a_poligono_canvas(self, px, py, puntos_img, cerrado=False):
        if len(puntos_img) < 2:
            return 1e9
        dmin = 1e9
        nseg = len(puntos_img) if cerrado and len(puntos_img) >= 3 else len(puntos_img) - 1
        for i in range(nseg):
            d = self.distancia_punto_segmento_canvas(px, py, puntos_img[i], puntos_img[(i + 1) % len(puntos_img)])
            dmin = min(dmin, d)
        return dmin

    def borrar_elemento_en(self, x_canvas, y_canvas):
        candidatos = []
        umbral = 14

        # Distancias medidas
        for i, med in enumerate(self.mediciones):
            d = self.distancia_punto_segmento_canvas(x_canvas, y_canvas, med["C"], med["D"])
            if d <= umbral:
                candidatos.append((d, "distancia", i))

        # Superficies: borde o interior
        for i, sup in enumerate(self.superficies):
            d_borde = self.distancia_a_poligono_canvas(x_canvas, y_canvas, sup["puntos"], cerrado=True)
            if d_borde <= umbral:
                candidatos.append((d_borde, "superficie", i))
            elif self.punto_en_poligono_canvas(x_canvas, y_canvas, sup["puntos"]):
                candidatos.append((umbral + 1, "superficie", i))

        # Poligonales
        for i, linea in enumerate(self.poligonales):
            d = self.distancia_a_poligono_canvas(x_canvas, y_canvas, linea, cerrado=False)
            if d <= umbral:
                candidatos.append((d, "poligonal", i))

        # Ángulos: cualquiera de sus dos lados
        for i, ang in enumerate(self.angulos):
            pts = ang.get("puntos", [])
            if len(pts) == 3:
                d1 = self.distancia_punto_segmento_canvas(x_canvas, y_canvas, pts[1], pts[0])
                d2 = self.distancia_punto_segmento_canvas(x_canvas, y_canvas, pts[1], pts[2])
                d = min(d1, d2)
                vx, vy = self.img_a_canvas(*pts[1])
                d = min(d, math.hypot(x_canvas - vx, y_canvas - vy))
                if d <= umbral:
                    candidatos.append((d, "angulo", i))

        if not candidatos:
            self.estado.config(text="Borrar: no se ha encontrado ningún elemento bajo el cursor")
            return

        candidatos.sort(key=lambda t: t[0])
        _, tipo, idx = candidatos[0]
        self.guardar_estado()

        if tipo == "distancia":
            del self.mediciones[idx]
            self.dist_medida_var.set("")
        elif tipo == "superficie":
            del self.superficies[idx]
            self.calcular_superficie()
        elif tipo == "poligonal":
            del self.poligonales[idx]
            self.calcular_poligonal()
        elif tipo == "angulo":
            del self.angulos[idx]
            self.angulo_var.set("")

        self.actualizar_calculos()
        self.dibujar()

    # ============================================================
    # HISTORIAL / DESHACER
    # ============================================================

    def guardar_estado(self):
        estado = {
            "puntos": copy.deepcopy(self.puntos),
            "mediciones": copy.deepcopy(self.mediciones),
            "puntos_superficie": copy.deepcopy(self.puntos_superficie),
            "superficie_cerrada": self.superficie_cerrada,
            "superficies": copy.deepcopy(self.superficies),
            "puntos_poligonal": copy.deepcopy(self.puntos_poligonal),
            "poligonales": copy.deepcopy(self.poligonales),
            "puntos_angulo": copy.deepcopy(self.puntos_angulo),
            "angulos": copy.deepcopy(self.angulos),
            "estado_click": self.estado_click,
            "dist_medida": self.dist_medida_var.get(),
            "superficie": self.superficie_var.get(),
            "perimetro": self.perimetro_var.get(),
            "poligonal": self.poligonal_var.get(),
            "angulo": self.angulo_var.get(),
            "modo_borrar": self.modo_borrar,
        }
        self.historial.append(estado)
        if len(self.historial) > 40:
            self.historial.pop(0)

    def deshacer_ultimo(self, event=None):
        if not self.historial:
            return
        e = self.historial.pop()
        self.puntos = e["puntos"]
        self.mediciones = e["mediciones"]
        self.puntos_superficie = e["puntos_superficie"]
        self.superficie_cerrada = e["superficie_cerrada"]
        self.superficies = e["superficies"]
        self.puntos_poligonal = e["puntos_poligonal"]
        self.poligonales = e["poligonales"]
        self.puntos_angulo = e["puntos_angulo"]
        self.angulos = e["angulos"]
        self.estado_click = e["estado_click"]
        self.dist_medida_var.set(e["dist_medida"])
        self.superficie_var.set(e["superficie"])
        self.perimetro_var.set(e["perimetro"])
        self.poligonal_var.set(e["poligonal"])
        self.angulo_var.set(e["angulo"])
        self.modo_borrar = e.get("modo_borrar", False)
        if hasattr(self, "btn_borrar"):
            self.btn_borrar.config(text="Borrar ON" if self.modo_borrar else "Borrar OFF", relief=tk.SUNKEN if self.modo_borrar else tk.RAISED)
            self.canvas.config(cursor="dotbox" if self.modo_borrar else "cross")
        self.actualizar_calculos()
        self.dibujar()

    # ============================================================
    # EXPORTACIÓN PDF / DXF / CALIBRACIÓN
    # ============================================================

    def guardar_calibracion_adjunta(self, ruta_base):
        ancho_img, alto_img = self.img_original.size if self.img_original is not None else (None, None)

        datos = {
            "version_calibracion": 2,
            "tipo": self.calibracion_tipo,
            "dist_calibrada": self.dist_calibrada,
            "coord_calibrada": self.coord_calibrada,
            "distancia_real": self.dist_calibracion_var.get() if hasattr(self, "dist_calibracion_var") else "",
            "puntos": self.puntos,
            "coord_p1_img": self.coord_p1_img,
            "coord_p2_img": self.coord_p2_img,
            "coord_p1_real": self.coord_p1_real,
            "coord_p2_real": self.coord_p2_real,
            "coord_scale": self.coord_scale,
            "coord_rot": self.coord_rot,
            "pagina": self.pagina_actual + 1,
            "rotacion": self.rotacion,
            "image_width": ancho_img,
            "image_height": alto_img,
            "zoom_pdf": self.zoom_pdf,
        }
        ruta_json = os.path.splitext(ruta_base)[0] + "-calib.json"
        with open(ruta_json, "w", encoding="utf-8") as f:
            json.dump(datos, f, ensure_ascii=False, indent=2)

    def guardar_pdf_rotulado(self):
        if self.img_original is None:
            return
        ruta = filedialog.asksaveasfilename(
            title="Guardar PDF rotulado",
            defaultextension=".pdf",
            filetypes=[("PDF", "*.pdf")]
        )
        if not ruta:
            return
        try:
            img = self.img_original.convert("RGB").copy()
            draw = ImageDraw.Draw(img)
            self.dibujar_anotaciones_pil(draw)
            img.save(ruta, "PDF", resolution=600.0, quality=100)
            if self.factor_escala() is not None:
                self.guardar_calibracion_adjunta(ruta)
            messagebox.showinfo("PDF guardado", "PDF rotulado guardado correctamente.")
        except Exception as e:
            messagebox.showerror("Error", f"No se pudo guardar el PDF:\n{e}")

    def dibujar_anotaciones_pil(self, draw):
        try:
            font = ImageFont.truetype("arial.ttf", 32)
        except Exception:
            font = ImageFont.load_default()

        def line(p1, p2, color, text=None):
            draw.line([p1, p2], fill=color, width=3)
            r = 5
            draw.ellipse([p1[0]-r, p1[1]-r, p1[0]+r, p1[1]+r], outline=color, width=3)
            draw.ellipse([p2[0]-r, p2[1]-r, p2[0]+r, p2[1]+r], outline=color, width=3)
            if text:
                mx = (p1[0] + p2[0]) / 2
                my = (p1[1] + p2[1]) / 2
                draw.text((mx + 8, my + 8), text, fill=color, font=font)

        if self.puntos["A"] and self.puntos["B"]:
            line(self.puntos["A"], self.puntos["B"], "blue", "Calibración")
        for m in self.mediciones:
            line(m["C"], m["D"], "red", f"{m['valor']:.2f} m")
        for sup in self.superficies:
            pts = sup["puntos"]
            for i in range(len(pts)):
                draw.line([pts[i], pts[(i+1)%len(pts)]], fill="green", width=3)
            cx = sum(p[0] for p in pts) / len(pts)
            cy = sum(p[1] for p in pts) / len(pts)
            draw.text((cx, cy), f"{sup['area']:.2f} m2 / {sup['perimetro']:.2f} m", fill="green", font=font)
        for linea in self.poligonales:
            for i in range(len(linea)-1):
                draw.line([linea[i], linea[i+1]], fill="orange", width=3)
            esc = self.factor_escala()
            if esc and len(linea) >= 2:
                lon = sum(math.hypot(linea[i+1][0]-linea[i][0], linea[i+1][1]-linea[i][1]) for i in range(len(linea)-1)) * esc
                draw.text(linea[len(linea)//2], f"{lon:.2f} m", fill="orange", font=font)
        for ang in self.angulos:
            p1, v, p3 = ang["puntos"]
            draw.line([v, p1], fill=(0, 166, 214), width=3)
            draw.line([v, p3], fill=(0, 166, 214), width=3)
            draw.text((v[0]+10, v[1]+10), f"{ang['valor']:.0f}°", fill=(0, 166, 214), font=font)

    def punto_dxf(self, p):
        """Convierte punto de imagen/PDF a coordenada DXF.
        Si existe calibración por coordenadas, exporta en coordenadas reales.
        Si solo existe calibración por distancia, exporta en un sistema local en metros.
        """
        if self.coord_calibrada:
            c = self.pixel_a_coord(p[0], p[1])
            if c:
                return c
        esc = self.factor_escala() or 1.0
        return p[0] * esc, -p[1] * esc

    def transformacion_imagen_dxf(self):
        """Devuelve origen y vectores unitarios para insertar la imagen en DXF.
        El vector U corresponde a 1 pixel en X; el vector V a 1 pixel en Y.
        """
        if self.img_original is None:
            return (0.0, 0.0), (1.0, 0.0), (0.0, -1.0)

        ancho, alto = self.img_original.size
        p0 = self.punto_dxf((0, 0))
        px = self.punto_dxf((ancho, 0))
        py = self.punto_dxf((0, alto))

        ux = ((px[0] - p0[0]) / float(ancho), (px[1] - p0[1]) / float(ancho))
        vy = ((py[0] - p0[0]) / float(alto), (py[1] - p0[1]) / float(alto))
        return p0, ux, vy

    def guardar_imagen_fondo_para_dxf(self, ruta_dxf):
        """Guarda la página renderizada como PNG junto al DXF y crea también un world file PGW.
        El DXF referencia ese PNG como fondo. El PGW permite usar la imagen también como raster georreferenciado.
        """
        if self.img_original is None:
            return None

        base, _ = os.path.splitext(ruta_dxf)
        ruta_img = base + "_fondo.png"
        ruta_pgw = base + "_fondo.pgw"

        self.img_original.convert("RGB").save(ruta_img, "PNG")

        p0, ux, vy = self.transformacion_imagen_dxf()
        # World file: A, D, B, E, C, F. C/F son centro del pixel superior izquierdo.
        c_x = p0[0] + 0.5 * ux[0] + 0.5 * vy[0]
        c_y = p0[1] + 0.5 * ux[1] + 0.5 * vy[1]
        with open(ruta_pgw, "w", encoding="utf-8") as f:
            f.write(f"{ux[0]:.12f}\n")
            f.write(f"{ux[1]:.12f}\n")
            f.write(f"{vy[0]:.12f}\n")
            f.write(f"{vy[1]:.12f}\n")
            f.write(f"{c_x:.12f}\n")
            f.write(f"{c_y:.12f}\n")

        return ruta_img

    def guardar_dxf(self):
        """Exporta un DXF R12 sencillo y robusto con todas las anotaciones vectoriales.

        No inserta imágenes ni el PDF. Exporta únicamente:
        - calibraciones,
        - distancias,
        - superficies,
        - poligonales,
        - ángulos,
        - rótulos,
        ordenados por capas y con colores equivalentes a los usados en pantalla.
        """
        if self.img_original is None:
            messagebox.showwarning("Sin PDF", "Primero debe abrir un PDF.")
            return

        ruta = filedialog.asksaveasfilename(
            title="Guardar DXF",
            defaultextension=".dxf",
            filetypes=[("DXF", "*.dxf")]
        )
        if not ruta:
            return

        try:
            entidades = []

            capas = [
                ("CALIBRACION", 5),          # Azul
                ("MEDICIONES", 1),           # Rojo
                ("ROTULOS_MEDICION", 1),
                ("SUPERFICIES", 3),          # Verde
                ("ROTULOS_SUPERFICIE", 3),
                ("POLIGONALES", 30),         # Naranja
                ("ROTULOS_POLIGONAL", 30),
                ("ANGULOS", 4),              # Cian
                ("ROTULOS_ANGULO", 4),
            ]

            def limpiar_texto(txt):
                return str(txt).replace("²", "2").replace("°", " deg").replace("\n", " ")

            def punto(p):
                x, y = self.punto_dxf(p)
                return float(x), float(y)

            def altura_texto():
                esc = self.factor_escala() or 1.0
                return max(esc * 45.0, 0.20)

            def add_line(layer, color, p1, p2):
                x1, y1 = punto(p1)
                x2, y2 = punto(p2)
                entidades.append(
                    "0\nLINE\n"
                    f"8\n{layer}\n62\n{color}\n"
                    f"10\n{x1:.6f}\n20\n{y1:.6f}\n30\n0.0\n"
                    f"11\n{x2:.6f}\n21\n{y2:.6f}\n31\n0.0\n"
                )

            def add_text(layer, color, p, txt, h=None):
                x, y = punto(p)
                if h is None:
                    h = altura_texto()
                entidades.append(
                    "0\nTEXT\n"
                    f"8\n{layer}\n62\n{color}\n"
                    f"10\n{x:.6f}\n20\n{y:.6f}\n30\n0.0\n"
                    f"40\n{h:.6f}\n1\n{limpiar_texto(txt)}\n"
                    "50\n0.0\n7\nSTANDARD\n72\n0\n73\n0\n"
                )

            def add_polyline(layer, color, pts, closed=False):
                if len(pts) < 2:
                    return
                flag = 1 if closed else 0
                partes = [
                    "0\nPOLYLINE\n"
                    f"8\n{layer}\n62\n{color}\n66\n1\n70\n{flag}\n"
                ]
                for p in pts:
                    x, y = punto(p)
                    partes.append(
                        "0\nVERTEX\n"
                        f"8\n{layer}\n62\n{color}\n"
                        f"10\n{x:.6f}\n20\n{y:.6f}\n30\n0.0\n"
                    )
                partes.append("0\nSEQEND\n")
                entidades.append("".join(partes))

            def add_circle(layer, color, p, radio):
                x, y = punto(p)
                entidades.append(
                    "0\nCIRCLE\n"
                    f"8\n{layer}\n62\n{color}\n"
                    f"10\n{x:.6f}\n20\n{y:.6f}\n30\n0.0\n40\n{radio:.6f}\n"
                )

            def add_arc_as_polyline(layer, color, centro, p1, p2, segmentos=24):
                # Arco en el sistema de imagen, luego cada vértice se transforma a DXF.
                cx, cy = centro
                a1 = math.atan2(p1[1] - cy, p1[0] - cx)
                a2 = math.atan2(p2[1] - cy, p2[0] - cx)
                da = (a2 - a1 + math.pi) % (2 * math.pi) - math.pi
                r1 = math.hypot(p1[0] - cx, p1[1] - cy)
                r2 = math.hypot(p2[0] - cx, p2[1] - cy)
                r = max(8.0, min(r1, r2) * 0.22)
                if r <= 0:
                    return
                pts = []
                for i in range(segmentos + 1):
                    a = a1 + da * i / segmentos
                    pts.append((cx + r * math.cos(a), cy + r * math.sin(a)))
                add_polyline(layer, color, pts, closed=False)

            def centroide(pts):
                if not pts:
                    return (0, 0)
                return (sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts))

            def longitud_linea(pts):
                esc = self.factor_escala() or 1.0
                return sum(math.hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]) for i in range(len(pts) - 1)) * esc

            radio_punto = max((self.factor_escala() or 1.0) * 6.0, 0.05)

            # Calibración por distancia.
            if self.puntos.get("A") and self.puntos.get("B"):
                add_line("CALIBRACION", 5, self.puntos["A"], self.puntos["B"])
                add_circle("CALIBRACION", 5, self.puntos["A"], radio_punto)
                add_circle("CALIBRACION", 5, self.puntos["B"], radio_punto)
                mx = (self.puntos["A"][0] + self.puntos["B"][0]) / 2
                my = (self.puntos["A"][1] + self.puntos["B"][1]) / 2
                add_text("CALIBRACION", 5, (mx, my), "Calibracion")

            # Calibración por coordenadas.
            if getattr(self, "coord_p1_img", None) and getattr(self, "coord_p2_img", None):
                add_line("CALIBRACION", 5, self.coord_p1_img, self.coord_p2_img)
                add_circle("CALIBRACION", 5, self.coord_p1_img, radio_punto)
                add_circle("CALIBRACION", 5, self.coord_p2_img, radio_punto)
                mx = (self.coord_p1_img[0] + self.coord_p2_img[0]) / 2
                my = (self.coord_p1_img[1] + self.coord_p2_img[1]) / 2
                add_text("CALIBRACION", 5, (mx, my), "Calibracion coordenadas")

            # Medidas de distancia.
            for m in getattr(self, "mediciones", []):
                c = m.get("C")
                d = m.get("D")
                if c and d:
                    add_line("MEDICIONES", 1, c, d)
                    add_circle("MEDICIONES", 1, c, radio_punto)
                    add_circle("MEDICIONES", 1, d, radio_punto)
                    add_text("ROTULOS_MEDICION", 1, ((c[0] + d[0]) / 2, (c[1] + d[1]) / 2), f"{m.get('valor', 0):.2f} m")

            # Superficies.
            for sup in getattr(self, "superficies", []):
                pts = sup.get("puntos", [])
                if len(pts) >= 3:
                    add_polyline("SUPERFICIES", 3, pts, closed=True)
                    for p in pts:
                        add_circle("SUPERFICIES", 3, p, radio_punto)
                    ptxt = centroide(pts)
                    area = sup.get("area", 0.0)
                    per = sup.get("perimetro", 0.0)
                    add_text("ROTULOS_SUPERFICIE", 3, ptxt, f"{area:.2f} m2 / {per:.2f} m")

            # Poligonales.
            for linea in getattr(self, "poligonales", []):
                if len(linea) >= 2:
                    add_polyline("POLIGONALES", 30, linea, closed=False)
                    for p in linea:
                        add_circle("POLIGONALES", 30, p, radio_punto)
                    add_text("ROTULOS_POLIGONAL", 30, linea[len(linea) // 2], f"{longitud_linea(linea):.2f} m")

            if getattr(self, "puntos_poligonal", None) and len(self.puntos_poligonal) >= 2:
                linea = self.puntos_poligonal
                add_polyline("POLIGONALES", 30, linea, closed=False)
                for p in linea:
                    add_circle("POLIGONALES", 30, p, radio_punto)
                add_text("ROTULOS_POLIGONAL", 30, linea[len(linea) // 2], f"{longitud_linea(linea):.2f} m")

            # Ángulos.
            for ang in getattr(self, "angulos", []):
                pts = ang.get("puntos", [])
                if len(pts) == 3:
                    p1, v, p3 = pts
                    add_line("ANGULOS", 4, v, p1)
                    add_line("ANGULOS", 4, v, p3)
                    add_circle("ANGULOS", 4, v, radio_punto)
                    add_circle("ANGULOS", 4, p1, radio_punto)
                    add_circle("ANGULOS", 4, p3, radio_punto)
                    add_arc_as_polyline("ANGULOS", 4, v, p1, p3)
                    add_text("ROTULOS_ANGULO", 4, v, f"{ang.get('valor', 0):.0f} deg")

            if not entidades:
                messagebox.showwarning("Sin anotaciones", "No hay anotaciones para exportar a DXF.")
                return

            def layer_record(nombre, color):
                return f"0\nLAYER\n2\n{nombre}\n70\n0\n62\n{color}\n6\nCONTINUOUS\n"

            dxf = []
            dxf.append("0\nSECTION\n2\nHEADER\n9\n$ACADVER\n1\nAC1009\n9\n$INSUNITS\n70\n6\n0\nENDSEC\n")
            dxf.append("0\nSECTION\n2\nTABLES\n")
            dxf.append("0\nTABLE\n2\nLTYPE\n70\n1\n0\nLTYPE\n2\nCONTINUOUS\n70\n0\n3\nSolid line\n72\n65\n73\n0\n40\n0\n0\nENDTAB\n")
            dxf.append(f"0\nTABLE\n2\nLAYER\n70\n{len(capas)}\n")
            for nombre, color in capas:
                dxf.append(layer_record(nombre, color))
            dxf.append("0\nENDTAB\n")
            dxf.append("0\nTABLE\n2\nSTYLE\n70\n1\n0\nSTYLE\n2\nSTANDARD\n70\n0\n40\n0\n41\n1\n50\n0\n71\n0\n42\n2.5\n3\ntxt\n4\n\n0\nENDTAB\n")
            dxf.append("0\nENDSEC\n")
            dxf.append("0\nSECTION\n2\nENTITIES\n")
            dxf.extend(entidades)
            dxf.append("0\nENDSEC\n0\nEOF\n")

            with open(ruta, "w", encoding="ascii", errors="ignore") as f:
                f.write("".join(dxf))

            messagebox.showinfo("DXF guardado", "DXF guardado correctamente con todas las anotaciones vectoriales.")

        except Exception as e:
            messagebox.showerror("Error", f"No se pudo guardar el DXF:\n{e}")



if __name__ == "__main__":
    root = tk.Tk()
    root.state("zoomed")
    app = MidePlano(root)
    root.mainloop()
