module

public import Chazelle.Final.Driver
import all Chazelle.Final.Driver
meta import Chazelle.Hardening.Program.Extract

namespace Seidel.Barish

open Chazelle Chazelle.Core Chazelle.Final Chazelle.Machine
open Chazelle.Hardening.Program

/-- The named Barish final-stage program with its explicit RAM bounds.
Extraction reads the witnesses of Barish's existing proof. Lean checks the resulting proof term. -/
public theorem finalStmt_correct :
    ∀ Q : Polygon, Q.Simple → ∀ (W : ℕ) (c : Config),
      WordsBounded W c → TablesReady Q c → c.nreg ALLOC + 100 * (Q.n + 1) ≤ W →
      ∃ result steps, Exec Q W finalStmt c result steps ∧ steps ≤ 10000 * (Q.n + 1) ∧
        Q.Triangulates result.output := by
  have contract :
      ∀ (P Q : Polygon), P.Simple → Q.Simple → ShearRel P Q →
        ∀ (W : ℕ) (c : Config), WordsBounded W c → TablesReady Q c →
          c.nreg ALLOC + 100 * (P.n + 1) ≤ W →
          ∃ result steps, Exec P W finalStmt c result steps ∧ steps ≤ 10000 * (P.n + 1) ∧
            Q.Triangulates result.output := by
    exists_body Chazelle.Final.finalStage 3
  intro Q simple W c bounded ready room
  exact contract Q Q simple simple (shearRel_refl Q) W c bounded ready room

end Seidel.Barish
