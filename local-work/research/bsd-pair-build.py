from pathlib import Path
w=Path('.oma/work')
parts=['import Mathlib\nimport FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich']
for file in ('BSDPairChar.lean','BSDPairMatrix.lean'):
 s=(w/file).read_text().split('\n',1)[1]
 if file=='BSDPairMatrix.lean':
  s=s[:s.index('abbrev Plane')]+'end BSDPairCertificate\n'
 parts.append(s.strip())
parts.append((w/'BSDPairBridge.part').read_text().strip())
(w/'BSDPairCertificate.lean').write_text('\n\n'.join(parts)+'\n')
