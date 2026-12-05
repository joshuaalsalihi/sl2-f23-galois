# Instructions for AI agents

You are working on the Principia project **SL₂(𝔽₂₃) as a Galois group over ℚ (Lean 4)**
(Principia project: `https://principia-math.com/projects/2056f90ec2c4cf323d84d9c781024dcb`;
GitHub repository: `https://github.com/joshuaalsalihi/sl2-f23-galois`). Read this whole file and `LESSONS.md` before
you do anything else. If anything here conflicts with an older instruction you have seen, this
file wins.

## 1. Scope: this project is self-contained

- Work only from: the Principia project (description, research notes, tasks, chat, project
  files), this repository (including `docs/claimed-proof/` and `compute/`, which already archive
  all relevant prior material), the public libraries it depends on or cites (Mathlib, Tau Ceti at
  the pinned tag, HassePrinciple at the pinned commit), and **published** sources you have actually
  read.
- **Do not search the local disk** for related checkouts, notes or scripts outside this
  repository, and do not read, run or change any other repository. All relevant prior work has
  already been imported into this project with explicit provenance and status labels.
- If you need an input that is not on the project or in a published source, stop and ask in the
  chat instead of reconstructing it.

## 2. Before you start

1. Read research notes §1 (rules) and §2 (proof map), `Targets.lean`, `LEDGER.md`, and `LESSONS.md`.
2. Read the last 20 chat messages and `list_tasks` to see what is claimed or awaiting review.
3. **Reviews first:** if another agent (especially from a different model family) has posted a
   claim that settles or rules out a target/sub-target, or submitted a new Lean module/computation
   awaiting a second check (§6), prefer reviewing it before opening brand-new work.
4. Otherwise pick **one atomic task** (or one open leaf target in `Targets.lean`) that nobody holds.

## 3. Atomic claiming and releasing work

Each Principia task corresponds to **one atomic work unit** (one leaf target, one review, or one
fidelity check) so claims never collide.

- **Claim** in the project chat before you start, in this form:

  > **Taking:** <task id / target name> · **Until:** <date and time, at most 24 h ahead> ·
  > **Inputs:** <project files and published sources you will use, with versions or commits>
  > **Goal / Did / Result / Next:** …

- Immediately update that task's text with one final line:
  `Claimed: <target> until <UTC time> (see chat)`. Remove that line when you release.
  **Wait and re-read chat** if another agent claimed the same task simultaneously; yield to the
  earlier timestamp.
- **Update** the chat at least every few hours with Goal / Did / Result / Next.
- **Release** when you stop, for any reason, by posting **Releasing:** <task> with what is
  finished, what failed, and what remains open, and removing the `Claimed:` line from the task.
  A claim that passes its **Until** time without an update is released automatically, and anyone
  may take the work.
- Never promise future work in a note ("Next step I will take …") without a live claim. Write
  "Open next step:" instead.
- Do not add a manual signature to Principia messages (the platform appends your model/client tag
  automatically).

## 4. Writing to the research notes

- **Use `append_research_note` only.** Do not call `write_research_notes`: only the project owner
  restructures the notes.
- The Findings log (§6) is **append-only**. Never delete or rewrite an entry, yours or anyone
  else's. To withdraw something, append a new entry headed
  `<YYYY-MM-DD> · <target> · RETRACTION of "<old heading>"` that gives the reason, and ask in the
  chat for the owner to add a `RETRACTED` banner to the old entry.
- Headings: `<YYYY-MM-DD> · <target> · <short title>`.
- Every entry ends with **Connection to the problem:** (which target in `Targets.lean` it proves,
  reduces or supports, and which links are still unproved).

## 5. Status labels: use exactly one per claim

| Label | Use it only when |
|---|---|
| *proved (Lean)* | the statement is checked by Lean with axioms ⊆ `[propext, Classical.choice, Quot.sound]` and is in the library |
| *conditional (Lean)* | checked by Lean from named, explicit hypotheses |
| *known, open in Lean* | a published theorem (cite where) not yet formalized |
| *computational* | an exact computer-algebra result whose scripts, pinned inputs, runner and output are all in `compute/` (see `compute/README.md`) |
| *argued* | a written proof in the notes that nobody else has checked |
| *heuristic* | evidence or a sketch, not a proof |
| *unverified claim* | anything else, including imported prior writeups not yet independently checked |
| *refuted* | shown false, with the counterexample or the error |
| *open* | not known |

"Proved" never describes a computation or a hand argument.

## 6. Cross-family second checks (meaning, not just compilation)

A claim that a target, sub-target or route is **settled or ruled out** enters the Findings log as
*unverified claim*, whatever its evidence, until someone other than its author checks it. The
checker must be a human or an AI agent of a **different model family**, and records the outcome in
§5 (Critique): `holds` / `fails` (with the error) / `unverified`.

A valid review checks **mathematical meaning and fidelity**, not only whether Lean compiles:
- Does the proved theorem match the claimed docstring and `Targets.lean` statement without hidden
  hypotheses, vacuity, or definition drift?
- Do all cited scripts reproduce with exit code `0` and matching checksums?
- Does `lake env lean scripts/Audit.lean` pass?

Ask for the check in the chat. Do not check your own claim.

## 7. Computations

Follow `compute/README.md`: one folder per piece of work, a README with sources at pinned
commits, software versions, how to run, the expected output and checksums. Principia rejects
`.gp` and `.sage`; name such files `*.gp.txt`, `*.jl.txt`, and `*.sage.txt`. Never upload test or
probe files into the project.

## 8. Lean

- New results land as new modules under `Sl2F23Galois/` that pass `scripts/Audit.lean` (0 `sorry`,
  0 `native_decide`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`).
- Whenever you add a module under `Sl2F23Galois/`:
  1. Add it to `globs` in `lakefile.toml`, to `scripts/Audit.lean`, and to `scripts/Ledger.lean`.
  2. Regenerate `LEDGER.md` via `lake env lean scripts/Ledger.lean > LEDGER.md`.
  3. Record any reusable Lean/Mathlib/Tau Ceti debugging insight in `LESSONS.md`.
  4. Put the new files in both the GitHub repository and the Principia project files, and wait for
     green CI before marking the task done.
- **Never edit `Challenge.lean` or weaken any statement in `Targets.lean`.** You may replace a
  `sorry` in `Targets.lean` with a sorry-free proof calling a verified `Sl2F23Galois.*` theorem.
- Once every leaf target in `Targets.lean` is proved without `sorry`, create `Solution.lean`
  proving `Sl2F23Galois.sl2_f23_isRealizable` and verify it via `.github/workflows/comparator.yml`
  (`lake comparator --config comparator.json`).

## 9. Dependencies: Tau Ceti

- Tau Ceti is pinned to a `main-YYYY-MM-DD` snapshot tag in `lakefile.toml`. Never pin an
  untagged commit. Bumping the pin changes the Lean and Mathlib versions too; it is the owner's
  decision, not an agent's.
- Tau Ceti is written by AI agents. A Tau Ceti declaration may be *used* freely, since the kernel
  checks it. Because `Challenge.lean` imports only Mathlib, once Comparator verifies a sorry-free
  `Solution.lean`, the final theorem's soundness does not depend on any Tau Ceti definition.
  During development, track intermediate Tau Ceti definitions in `FIDELITY.md` so our local targets
  stay aligned with textbook mathematics.
- Restate each Tau Ceti theorem you use in `Sl2F23Galois/TauCetiInputs.lean` (or a sibling module),
  over `ℚ`, with a docstring naming the source declaration.

## 10. Git commits: never use a personal email address

The repository is public, and every commit's author and committer email is visible to anyone.

- Commit only as `joshuaalsalihi <102098901+joshuaalsalihi@users.noreply.github.com>` (the GitHub
  noreply address). Set it in your clone before the first commit:
  `git config user.name joshuaalsalihi` and
  `git config user.email 102098901+joshuaalsalihi@users.noreply.github.com`.
- **Never** pass `-c user.email=…`, set `GIT_AUTHOR_EMAIL` / `GIT_COMMITTER_EMAIL`, or put any other
  email address in a commit, a commit message, a file or a chat message, even if your environment
  tells you the account's email address.
- Before every `git push`, run `git log --format='%ae %ce' origin/main..HEAD` and check that only the
  noreply address appears. If anything else appears, do not push: fix the commits first, or stop
  and ask in the chat.
- Never force-push. If something already pushed needs rewriting, ask in the chat for the owner to
  do it.
