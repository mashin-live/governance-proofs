# What the Mashin Governance Proofs Actually Prove

A plain-English guide to the machine-checked theorems in this repository. The exact counts are
derived, never typed: run `make count` (or read the table in [README.md](README.md)).

## The One-Sentence Version

These proofs verify that mashin's governance architecture is simultaneously as expressive as any programming system (Turing-complete) and fully governed (every effect is audited and controlled), and that these two properties share the same boundary. You don't lose power by adding governance.

Each theorem is about the proofs' model of the runtime, the model the shipped governance kernel is
extracted from. [CLAIMS.md](CLAIMS.md) says, part by part, what holds the running build to that model.

## Why Machine-Checked Proofs?

When a company says "our AI system is safe," they're making a claim. When they prove it in Coq, the computer has verified every logical step. There are no gaps, no hand-waving, no "trust us." If the proof compiles, the property holds. Every theorem in the repository, the lambda^intent research calculus included, compiles with zero
unfinished proofs (zero "Admitted" in Coq terminology), and `make verify` checks that for you.

The proofs were also tested against the production runtime with 70,000+ random inputs. Zero disagreements were found between what Coq says should happen and what the running system actually does. (One latent bug was caught on the 188th random input and fixed.)

---

## Part 1: The Core Safety Guarantee

### "No action without governance" (Safety.v)

**What it proves:** Every time a program tries to do something with real-world consequences (call an API, read a file, query an LLM, write to a database), it must pass through the governance pipeline first. There is no back door, no shortcut, no way to sneak an action past the checks.

**How it works:** The proof uses coinduction, a technique for reasoning about programs that could run forever. It shows that the governance wrapper structurally precedes every I/O event in the execution tree. It also shows that an action may follow only a check that answered yes: a refusal withdraws permission, and the permission one yes grants ends with the action it admitted, so the next action needs a yes of its own. This property is proved TRUE for governed programs and provably FALSE for ungoverned programs and for programs that act after a refusal, confirming the distinction is real and not vacuous.

**Why it matters:** Many systems claim to have guardrails, but the guardrails only cover the paths the developers thought of. This proof covers every path of the modeled program, including ones nobody anticipated.

### "One layer is enough" (Convergence.v)

**What it proves:** Stacking governance on top of governance doesn't add anything. One layer catches everything. The second application converges immediately to the same result.

**Why it matters:** You don't need defense-in-depth within the governance system itself. The architecture isn't relying on redundancy; a single layer is mathematically complete.

---

## Part 2: You Don't Lose Anything

### "You can compute anything" (Completeness.v)

**What it proves:** Mashin's four primitives (compute, remember, call, reason) are Turing-complete. This means they can express any computation that any programming language can express. The proof works by showing that register machine instructions (a known Turing-equivalent formalism from Minsky, 1967) map exactly onto these primitives.

The critical bonus: every translated program remains fully governed. Turing completeness is achieved while governance holds.

**Why it matters:** Some governance systems work by restricting what you can do. Mashin proves you can do everything and governance still applies. There is no expressiveness tax.

### "Four primitives, no more, no less" (Category.v, ExpressiveMinimality.v)

**What it proves:** The four primitives form a mathematical category (they compose correctly, satisfy associativity and identity laws, and the set is closed under composition). Furthermore, removing any single primitive loses expressive power. The set is minimal: you need all four, and four is enough.

### "LLMs don't break anything" (Oracle.v)

**What it proves:** Programs that invoke reasoning backends (modeled as oracles that can return arbitrary responses) are still fully governed. Adding any form of reasoning to a program doesn't create a governance bypass. The reasoning call is just another event in the governance pipeline.

### "Every cognitive capability is covered" (CognitiveArchitecture.v)

**What it proves:** The five cognitive capabilities (Compute, Remember, Reason, Act, Observe) each map to exactly one mashin primitive. And each primitive is essential: remove any one and you lose a cognitive capability. The primitives aren't arbitrary; they're the minimal set that covers everything an intelligent system needs to do.

---

## Part 3: The Boundary

### "Governance knows what it can and can't decide" (Rice.v)

**What it proves:** Structural properties (does this program have permission to call an API? what trust level does this agent have?) are decidable: governance can always compute an answer in finite time. But semantic properties (will this program ever finish? will it reach its goal?) are undecidable: no governance system can answer these in general.

**Why it matters:** This is honest about limits. Mashin's governance operates exactly where decisions are computable. It doesn't pretend to solve unsolvable problems.

### "Structural governance is the foundation" (Subsumption.v)

**What it proves:** Structural governance (checking permissions before actions execute) subsumes content governance (filtering what an LLM says). Any LLM, even one without content filtering, is safe under structural governance. But content filtering alone, without structural governance, is not safe.

The direction matters. You can't build a safe system from content filters alone, but you can build one from structural governance alone.

### "The expressiveness boundary IS the governance boundary" (CoterminousBoundary.v)

**What it proves:** This is the central claim. The boundary between what you can express and what you can govern is the same boundary. Governance doesn't shrink what's possible; it operates at exactly the point where computation meets effects. You don't trade off power for safety because they occupy the same space.

Six properties are proved simultaneously:
1. No expressiveness is lost by adding governance
2. Governance actually prevents things (it's not vacuous)
3. The four primitives are sufficient
4. The four primitives are necessary
5. Structural properties are decidable at this boundary
6. Content governance is subsumed

---

## Part 4: The Capstone

### "All of the above, together" (GovernedCognitiveCompleteness.v)

**What it proves:** A single theorem showing that one architecture simultaneously achieves:
- Turing completeness AND full governance
- Oracle completeness (LLM-augmented programs) AND governance
- Awareness of its own decidability limits
- Goal reachability guarantees (governance denials are safe, never incorrect)
- Complete cognitive coverage
- Structural subsumption of content governance
- Semantic transparency (governance is invisible when everything checks out)

This is the point of the entire verification effort, condensed into one theorem.

---

## Part 5: Self-Modification Is Safe

### "Code can inspect and modify itself, safely" (GovernedMetaprogramming.v)

**What it proves:** Programs can treat their own source code as data (inspect it, modify it, generate new programs). All of these operations are pure: reading or transforming code-as-data has no side effects. But the moment you want to turn modified code into a running program (materialization), governance kicks in.

There are 12 properties proved together:
- Form operations (reading/modifying code) are inert
- Materialization (running modified code) requires a governance decision
- No sequence of pure form operations can bypass the governance gate
- The coterminous boundary is preserved through self-modification

**Why it matters:** Self-modifying AI is one of the scariest capabilities. This proof shows there's exactly one chokepoint where modified code becomes execution, and that chokepoint is governed.

---

## Part 6: Distribution and Time

### "Governance works across networks" (NetworkGovernance.v)

**What it proves:** Calling a remote machine has identical governance to calling a local one. Capabilities can be narrowed (restricted) across boundaries but never widened. Hash chains detect tampering. The coterminous boundary holds across the network.

### "Changing the rules is itself governed" (TemporalPolicyEvolution.v)

**What it proves:** Governance policies can change over time, but the changes themselves are governed. Every policy change is recorded. Stricter policies preserve safety. Rolling back a policy is safe and auditable. The coterminous boundary persists across policy changes.

Governance applies to itself. There is no layer where the rules can change without oversight.

---

## Part 7: Infrastructure

The remaining modules provide the mathematical machinery that makes the above proofs possible:

| Module | What it does |
|--------|-------------|
| **Prelude.v** | Common imports and foundational lemmas |
| **Directives.v** | Defines the 14-event vocabulary all programs use for I/O |
| **Governance.v** | Defines the Gov operator (pre-check + post-record) |
| **Interpreter.v** | Proves governance distributes over program composition |
| **Functor.v** | Proves Gov follows mathematical functor laws |
| **TrustSpec.v** | Formalizes the trust level model (ordering, promotion, capability derivation) |
| **HashChainSpec.v** | Proves a valid hash chain shows any altered event, under the stated hypothesis that the hash is injective (no two inputs share a hash: an idealization of SHA-256's collision resistance, assumed and not proved) |
| **InterpreterSpec.v** | Formal spec matching the production runtime (tested with 70,000+ inputs) |
| **GoalDirected.v** | Proves governance denials are conservative (no action, not wrong action) |
| **Transparency.v** | Proves governance is invisible when all checks pass |
| **GovernanceAlgebra.v** | Proves governance satisfies five algebraic axioms |
| **MonoidalCategory.v** | Proves the category structure supports parallelism |
| **EffectAlgebra.v** | Proves effects form an algebra with no ambient (untracked) effects |
| **EffectHandlers.v** | Proves effect handlers compose while preserving capability bounds |
| **CapabilityComposition.v** | Proves capabilities narrow correctly through composition |
| **TraceSemantics.v** | Proves executions produce analyzable traces |
| **LedgerConnection.v** | Proves traces map to hash chains that show any altered event, under the same hypothesis and an injective encoding of events |
| **Extraction.v** | Extracts verified OCaml code from the proofs |

---

## Composition with GaaS

These proofs also compose with a separate Coq development that formalizes the GaaS paper (Pervez et
al., arXiv 2508.18765): every one of the 14 `DirectiveE` constructors maps to a GaaS action, and
coercive enforcement holds at every directive type. Structural governance guarantees every effect
reaches the enforcer; GaaS guarantees the enforcer decides correctly. That development is not part
of this repository and is not counted or checked by `make verify`.

---

## The Numbers

Every number here is checked by a command, not stated by hand:

- **Theorem and module counts:** `make count`, derived from `_CoqProject` and the sources (the
  table in [README.md](README.md) is generated by the same script, and `make verify` fails if it
  is stale).
- **0 unfinished proofs:** `make verify` (no `Admitted`, `admit`, `Axiom` or `Parameter` in the
  kernel or certified-execution sources, and `Print Assumptions` on every theorem).
- **Which theorem backs which claim:** [CLAIMS.md](CLAIMS.md).
- **70,000+ random tests** of the interpreter specification against the production runtime, zero
  disagreements; one real bug found on the 188th random input. This is a property-based test run
  in the product repository, reported here, not re-run by `make verify`.
- Compiled and verified with **Rocq 8.19.2** (formerly Coq).
