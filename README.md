# Verification Asymmetry under AI Substitution

**Wage-Ratio Inversion and Apprenticeship Thresholds**
Alex Chengyu Li | Lean 4 and Python | Version 0.5.0

[Paper on Zenodo](https://doi.org/10.5281/zenodo.20038847) |
[SSRN 6718418](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=6718418) |
[Software on Zenodo](https://doi.org/10.5281/zenodo.22058379)

How long can experienced workers keep reviewing drafts after new hires lose
the practice needed to qualify? This repository includes the formal arguments
and numerical illustration for the December 2026 paper.

## Reproduce the formal results

Install Python 3 and [elan](https://github.com/leanprover/elan). In the repository root run

~~~sh
lake exe cache get
python verify_revision.py
~~~

The toolchain is Lean 4.30.0-rc2. The manifest pins Mathlib at
388f44f89d70fbad0e1accb8fd62fc8c97714a85. The script builds the baseline,
compiles the 21 additional modules in dependency order, and checks the axiom
report for each declaration in [RevisionAudit.lean](RevisionAudit.lean).
[THEOREMS.tsv](THEOREMS.tsv) maps all 110 declarations, including definitions
and intermediate results, to the manuscript in reading order. Its final two
columns give the qualified declaration name and the source file.

* Appendix A. The cohort integral, exact last exit, relative price path and
  early decline in capacity are in Revision_Correspondence, Revision_Asymptotic,
  Revision_ClosedForm and Revision_Cohorts.
* Appendix B. Revision_Marginals, Revision_Production and Revision_Joint
  address marginal products, output boundaries and alternative learning.
* Appendix C. Revision_Direct and Revision_Incidence cover stationary and
  time-varying entrant values.
* Appendix D. Revision_Exposure, Revision_Benchmark, Revision_Variation and
  Revision_Cohorts cover workflow choice, the output comparison from a common
  history, and the marginal training gain.
* Appendix E. The aggregation results appear in the baseline and the
  revision modules listed in THEOREMS.tsv.

The [0.4.13 baseline](https://doi.org/10.5281/zenodo.22106392) used two
formula axioms for the main paper. Its historical modules and checks remain
available under VerificationAsymmetry/. The revised price and income proofs
derive those identities. The dependencies of the 110 declarations in
RevisionAudit.lean are confined to propext, Classical.choice and Quot.sound.
The economic assumptions enter as hypotheses. The archive also contains
earlier results outside this selection.

## Reproduce the figures

Install NumPy, SciPy and Matplotlib, then run

~~~sh
python r1_numerics.py
~~~

The script generates Fig1.png and Fig2.png, vector versions of the plots,
Revision_Transition.csv and Revision_NUMERICAL_CHECKS.json in the repository
root. The two scales are relative service prices and multiples of each
scenario's initial price ratio. Entries at zero review capacity have no
reported price. Parameter values are illustrative. The paper uses no
empirical dataset. The script checks the cohort calculation against numerical
integration and reports the training shares under four positive capture
rates.

## Citation and licence

Use [CITATION.cff](CITATION.cff) for software citation and [LICENSE](LICENSE)
for the MIT licence. The paper and the software have separate Zenodo records.
