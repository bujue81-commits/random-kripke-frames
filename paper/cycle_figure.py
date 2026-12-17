"""Draw the two successor matrices used in the fair-model manuscript."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

OUT = Path(__file__).with_name('cycle_figure.pdf')
ink, teal, rust = '#112F41', '#007581', '#AF4123'
c = Canvas(str(OUT), pagesize=(442, 117), invariant=1)
c.setTitle('One column repair of the missing four-cycle')


def label(x, y, string, color=ink, size=9, bold=False, centered=False):
    c.setFont('Helvetica-Bold' if bold else 'Helvetica', size)
    c.setFillColor(HexColor(color))
    (c.drawCentredString if centered else c.drawString)(x, y, string)


def matrix(x, fixed):
    for i, name in enumerate('0123c'):
        label(x+15*i+7, 88, name, centered=True)
        label(x-10, 71-15*i, name, centered=True)
        for j in range(5):
            absent = i < 4 and j == (i+1) % 4
            repaired = fixed and (i, j) == (3, 0)
            bg = teal if repaired else ('#FFE3D8' if absent else '#E6EFF2')
            c.setFillColor(HexColor(bg))
            c.rect(x+15*j, 67-15*i, 14, 14, fill=1, stroke=0)
            label(x+15*j+7, 71-15*i, '0' if absent and not repaired else '1',
                  '#FFFFFF' if repaired else (rust if absent else '#345869'),
                  bold=absent, centered=True)


matrix(13, False)
matrix(246, True)
label(50, 104, 'Missing cycle', centered=True, bold=True, size=10)
label(283, 104, 'Repaired path', centered=True, bold=True, size=10)
label(160, 60, 'Restore row 3, column 0', teal, 9, True, True)
c.setStrokeColor(HexColor(teal))
c.setLineWidth(1.2)
c.line(108, 49, 212, 49)
c.line(205, 53, 212, 49)
c.line(205, 45, 212, 49)
label(160, 31, 'All other entries agree', centered=True, size=8.5)
label(342, 87, 'Matrix key', bold=True, size=10)
label(342, 69, '0    missing edge', rust, bold=True)
label(342, 54, '1    present edge')
label(342, 39, '1    restored edge', teal, bold=True)
label(342, 17, 'c    centre')
c.showPage()
c.save()
