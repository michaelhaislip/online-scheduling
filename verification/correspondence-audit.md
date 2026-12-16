# Formal correspondence and reproduction

This is an edited summary of the independent AI-assisted audit supplied by the coordinator. Project labels and internal references were removed. No human peer review is claimed.

The reviewer rebuilt the original Lean sources with the pinned compiler and Mathlib. The rebuild succeeded. The audit reported the three standard foundational dependencies, no placeholders or unproved project axioms, and no substantive discrepancy in the assumptions, comparator, quantifiers or conclusions relative to the revised analytical theorem. A lower bound proved against a larger policy class applies to its intended subclasses.

Two arguments remain external to Lean. Measurable busy sets can be implemented by assigning the active jobs in index order to distinct available machines. Real online policies using only the revealed history and their own random source satisfy the formal agreement conditions. The reviewer examined both arguments and considered them sound.

The reviewer noted the different coefficient in the rate estimate and recommended committing the dependency manifest. The publication copy locks all nine packages. Its namespace was changed mechanically after the audit. The publication replay and [axiom log](axioms.txt) cover the renamed files. They are distinct from the independent rebuild.

## Reproduction record

The release preparation used Lean 4.36.0 with the Mathlib revision in the [manifest](../formal/lake-manifest.json), compiling from source in dependency order to an empty output directory against the pinned dependency cache. The 13 modules emitted 73 axiom reports. Each lists only propext, Classical.choice and Quot.sound. A source comparison reversing the namespace substitution preserved the audited text after line-ending normalization. See [reproduction instructions](../formal/README.md).

The [finite certificate replay](certificate-check.txt) is separate. Its four supplementary Python regression tests also passed. Neither check supplies an assumption to the Lean proofs.
