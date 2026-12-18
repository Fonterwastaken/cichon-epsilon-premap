# R56 independent review and publication preparation

> Historical planning note. Its pending Lean status and draft wording are superseded by the [R58 review packet](REVIEW_R58.md) and [successful R57 CI](CERTIFICATION_R57.md). External review, priority, and submission remain pending.

## Suggested reviewers (no response or endorsement obtained)

- Paweł Krupski — coauthor of the original 2008 question; institutional contact pawel.krupski@pwr.edu.pl, https://prac.im.pwr.edu.pl/~krupski/. Ask specifically whether the result matches Problem 16 and whether an earlier solution exists.
- Adam Bartoš — coauthor of the 2026 Selecta Mathematica paper on Fraïssé continua; institutional contact bartos@math.cas.cz, https://users.math.cas.cz/~bartos/. Ask specifically about the split-map amalgamation, normalization, and relation to existing categorical work.

The original problem's coauthor is especially suitable for statement and priority checks, but this is not a request for a journal-appointed referee report. Bartoš is an external subject-matter expert. Neither has endorsed the work. Any outreach must explicitly identify the candidate status, the incomplete Lean check, and extensive AI assistance.

## Release and publication status

The proof code and exact adapter at commit 5dc5746284f6e0abe646635104f0415d24b917cd are the certification target. Core Actions run 49749664164; upstream run 49749664125. Core run 22 has completed successfully, with all seven kernel audits passed. The first upstream run failed on a subtype inference error in the newer Mathlib, and a port-only patch has been prepared. See CERTIFICATION_R53.md.

MANUSCRIPT_R56.md now follows the actual inductive normalization and Tietze repair in Lean and adds an independent indecomposability check. A four-page LaTeX/PDF rendition of the same proof was compiled locally and visually inspected. It is not a machine-check certificate. The LaTeX source and PDF are provided separately in the conversation.

Before journal submission: require the actual final theorem and literal upstream negation to pass with standard Lean axioms only, reconcile any remaining proof/API changes with the paper, obtain independent mathematical and priority feedback, confirm human authorship and responsibility, and comply with the journal's AI disclosure rules. Topology and its Applications is a natural candidate journal because it published the original problem; see https://www.elsevier.com/about/policies-and-standards/generative-ai-policies-for-journals for current authorship and disclosure requirements. No journal submission is made by this commit.
