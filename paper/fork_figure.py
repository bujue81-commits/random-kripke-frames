"""Vector diagram of the countable fork. The hub is omitted."""
from math import hypot
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

pdf = Canvas(str(Path(__file__).with_name("fork_figure.pdf")),
             pagesize=(440, 119), invariant=1)
pdf.setTitle("The peripheral relation of the countable fork")
ink = '#13374A'
colors = {'A': '#085F68', 'C': '#963E21', 'D': '#354E8D'}


def text(x, y, s, size=10, color=ink, bold=False):
    pdf.setFillColor(HexColor(color))
    pdf.setFont('Helvetica-Bold' if bold else 'Helvetica', size)
    pdf.drawCentredString(x, y, s)


def arrow(x, y, u, v, lead=12.5):
    dist = hypot(u-x, v-y)
    a, b = (u-x)/dist, (v-y)/dist
    u, v = u-13*a, v-13*b
    pdf.setStrokeColor(HexColor(ink))
    pdf.setLineWidth(1.1)
    pdf.line(x+lead*a, y+lead*b, u, v)
    path = pdf.beginPath()
    path.moveTo(u, v)
    path.lineTo(u-6*a-2.5*b, v-6*b+2.5*a)
    path.lineTo(u-6*a+2.5*b, v-6*b-2.5*a)
    path.close()
    pdf.setFillColor(HexColor(ink))
    pdf.drawPath(path, stroke=0, fill=1)


def point(x, y, label, group):
    pdf.setFillColor(HexColor(colors[group]))
    pdf.circle(x, y, 12, stroke=0, fill=1)
    text(x, y-3.2, label, color='#FFFFFF', bold=True)


text(14, 58, '...', 14)
arrow(24, 59, 58, 59, 1)
for i in range(4):
    x = 58+i*50
    if i:
        arrow(x-50, 59, x, 59)
    point(x, 59, f't{3-i}', 'D' if i % 2 == 0 else 'A')
arrow(208, 59, 276, 97)
arrow(208, 59, 276, 21)
arrow(276, 97, 276, 21)
arrow(276, 21, 340, 59)
arrow(340, 59, 276, 97)
point(276, 97, 'u', 'C')
point(276, 21, 'v', 'D')
point(340, 59, 'w', 'A')
text(127, 88, "Incoming ray", bold=True)
text(208, 28, "Fork", bold=True)
for j, (group, value) in enumerate(colors.items()):
    y = 84-25*j
    pdf.setFillColor(HexColor(value))
    pdf.circle(390, y, 5, stroke=0, fill=1)
    text(406, y-3.5, group, color=value, bold=True)
pdf.showPage()
pdf.save()
