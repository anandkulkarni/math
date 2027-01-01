"""Vector drawing of the h=16 phenylene. Optional, requires reportlab."""
from math import pi, cos, sin, sqrt
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

c = Canvas("chain.pdf", pagesize=(222, 194), invariant=True)
c.setTitle("Phenylene chain with four left turns")
c.setAuthor("Anand Kulkarni")
r = 11.6
gap = (1+sqrt(3))*r
def point(x, y, theta, length):
    return (x+length*cos(theta*pi/180), y+length*sin(theta*pi/180))

def polygon(pts, fill, stroke):
    p = c.beginPath()
    p.moveTo(*pts[0])
    for xy in pts[1:]:
        p.lineTo(*xy)
    p.close()
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(stroke))
    c.setLineWidth(1.1)
    c.drawPath(p, stroke=1, fill=1)

x,y,theta = 111-1.5*gap, 97-1.5*sqrt(3)*gap, 0
rings = []
for i in range(1,17):
    ring = [point(x,y,a,r) for a in range(30,360,60)]
    if i>1:
        hi,lo = point(x,y,theta+150,r), point(x,y,theta-150,r)
        polygon([prev_hi,prev_lo,lo,hi],"#d4e5e6","#143749")
    rings.append((i,ring,x,y))
    if i in (4,7,10,13):
        theta += 60
    prev_hi,prev_lo = point(x,y,theta+30,r),point(x,y,theta-30,r)
    x,y = point(x,y,theta,gap)
for i,ring,x,y in rings:
    turn = i in (4,7,10,13)
    polygon(ring,"#006962" if turn else "#f5f9f9","#143749")
    c.setFillColor(HexColor("#ffffff" if turn else "#143749"))
    c.setFont("Helvetica-Bold",9)
    c.drawCentredString(x,y-3,str(i))
c.showPage()
c.save()
