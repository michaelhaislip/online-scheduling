# Third-party materials

The repository contains original source and references to dependencies. It does not distribute the Lean compiler, Mathlib, dependency sources or compiled caches. The pinned [manifest](formal/lake-manifest.json) gives the exact upstream URLs and revisions.

* [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) carry Apache 2.0 licenses. Upstream distributions retain their own notices.
* The inspected manifest dependencies aesop, batteries, importGraph, LeanSearchClient, plausible, proofwidgets and Qq carry Apache 2.0 licenses. Cli carries the MIT license. Each checkout retains its upstream LICENSE.
* The Python checkers use the standard library. No Python interpreter or third-party libraries are included.
* The PDF uses embedded subsets of standard TeX fonts. The repository contains no standalone font software. TeX packages are build dependencies.
* Bibliographic records identify external work. No third-party paper, scan or unpublished manuscript is included. The license texts in LICENSES/ retain their own status. The Creative Commons texts follow the [SPDX license list](https://github.com/spdx/license-list-data/tree/main/text).

The MIT grant covers the original proof and software files only. A distributor adding third-party software or cache archives must separately follow their terms.
