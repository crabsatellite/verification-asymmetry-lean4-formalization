from pathlib import Path
import subprocess
root = Path(__file__).resolve().parent
subprocess.run(['lake', 'build'], cwd=root, check=True)
modules = ['Formal', 'Analysis', 'Production', 'Boundaries', 'Joint', 'Transition', 'Marginals', 'Endpoints', 'ClosedForm', 'Paper', 'Correspondence', 'Coverage', 'Asymptotic', 'Exposure', 'Discount', 'Tangent', 'Benchmark', 'Variation', 'Direct', 'Incidence', 'Cohorts']
for name in modules:
    target = 'Revision_' + name
    subprocess.run(['lake','env','lean','--root=.','-o',str(Path('.lake/build/lib/lean') / (target + '.olean')),target + '.lean'], cwd=root, check=True)
audit = subprocess.run(['lake','env','lean','RevisionAudit.lean'], cwd=root, check=True,capture_output=True, encoding='utf-8',errors='replace').stdout
print(audit)
import re
expected = [line.split()[-1] for line in (root/'RevisionAudit.lean').read_text('utf8').splitlines() if line.startswith('#print axioms ')]
for name in expected:
    match = re.search(re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", audit)
    if match is None:
        if name + "' does not depend on any axioms" in audit: continue
        raise RuntimeError('Missing axiom report for ' + name)
    extra = {k.strip() for k in match[1].split(',') if k.strip()} - {'propext','Classical.choice','Quot.sound'}
    if extra: raise RuntimeError((name,extra))
print('Revision declarations checked:',len(expected))
