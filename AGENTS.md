# Publishing mathematical results

Use these conventions for [anandkulkarni/math](https://github.com/anandkulkarni/math). Follow the existing [A373348](A373348/) result and the paper, source, and code index in [Lance Fortnow’s AI-Papers](https://github.com/fortnow/AI-Papers).

## Organize the work

- Give each distinct result its own top-level folder. Use a stable identifier such as `A373348` or a short descriptive name. Keep revisions in the same folder.
- Update the root `README.md` under the appropriate subject. Preserve existing entries. Link the title to the result folder and provide direct links to the PDF, LaTeX source, verifier, and data where applicable.
- Add a concise description, the date, and the verification or review status. Distinguish a partial result or sequence extension from a resolution of a broader conjecture.

## Include in each folder

- A readable PDF and matching self-contained LaTeX source. Prefer standard packages and portable fonts. Give the exact build command.
- A `README.md` with the statement, significance, proof outline, sources, limitations, and reproduction instructions.
- For computational work, include runnable verification code, certificates, and necessary data. Document the environment, command, expected output, and exactly what the verifier establishes. For OEIS extensions, include the indexed decimal terms as `bNNNNNN.txt`.
- Credit prior work and identify human and AI contributions accurately in the note and README. Distinguish numerical evidence, exact computation, formal verification, and peer review. Claim only checks that actually ran.

## Lean verification

- Verify AI-generated mathematical proofs in Lean whenever tractable. Formalize the stated theorem, including its definitions, hypotheses and quantifiers. Compare the formal statement with the paper.
- Run Lean on the exact source being published. Check `#print axioms` for the main theorems. Do not claim verification for proofs that rely on `sorry`, `admit` or unproved extra axioms.
- Include the Lean source in the result folder and link it from the index. Record the Lean and mathlib versions, reproduction steps, verified statements and remaining gaps in the result README.
- When full formalization is impractical, explain the limitation and provide the strongest feasible checks. Label partial proofs, computational certificates and human review separately.

## Before and after publication

- Compile and inspect the PDF. Run the verifier from the result folder and check its output against the theorem and data. Check links and remove private information, local paths, and build artifacts.
- Publish only when requested. Use this public repository’s `main` branch by default. Preserve unrelated work. Treat third-party submissions as separate actions.
- Verify the folder, index links, and PDF as a signed-out reader. Return the result folder and a permanent PDF link pinned to the full commit hash for citations.
