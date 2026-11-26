import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

namespace Seidel.Shuffle

/-- Independent offsets for bounds n, n-1, ..., 2. -/
def Choices : Nat → Type
  | 0 | 1 => Unit
  | n+2 => Fin (n+2) × Choices (n+1)

/-- Request each bounded integer once. -/
def drawChoices {m : Type → Type} [Monad m] (draw : (n : Nat) → m (Fin (n+2))) :
    (n : Nat) → m (Choices n)
  | 0 | 1 => pure ()
  | n+2 => do
    let j ← draw n
    let tail ← drawChoices draw (n+1)
    pure (j, tail)

/-- Each step freezes the first remaining slot. Array bounds proofs erase. -/
def run {α : Type} : (n : Nat) → Choices n → (s : Nat) → (xs : Array α) →
    s+n ≤ xs.size → Array α
  | 0, _, _, xs, _ | 1, _, _, xs, _ => xs
  | n+2, (j, tail), s, xs, h =>
    run (n+1) tail (s+1) (xs.swap s (s+j.val) (by omega) (by have := j.isLt; omega))
      (by simp; omega)

def shuffle (xs : Array α) (c : Choices xs.size) := run xs.size c 0 xs (by omega)

/-- Streaming Fisher–Yates with one bounded draw and one swap per iteration.
The suffix length decreases and the array can be updated in place. -/
def generateFrom {m : Type → Type} [Monad m] {α : Type}
    (draw : (n : Nat) → m (Fin (n+2))) :
    (n : Nat) → (s : Nat) → (xs : Array α) → s+n ≤ xs.size → m (Array α)
  | 0, _, xs, _ | 1, _, xs, _ => pure xs
  | n+2, s, xs, h => do
    let j ← draw n
    generateFrom draw (n+1) (s+1)
      (xs.swap s (s+j.val) (by omega) (by have := j.isLt; omega)) (by simp; omega)

def generate {m : Type → Type} [Monad m] (draw : (n : Nat) → m (Fin (n+2)))
    (xs : Array α) := generateFrom draw xs.size 0 xs (by omega)

set_option backward.isDefEq.respectTransparency false in
theorem generateFrom_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (draw : (n : Nat) → m (Fin (n+2))) : ∀ n s (xs : Array α) h,
    generateFrom draw n s xs h = (do
      let c ← drawChoices draw n
      pure (run n c s xs h))
  | 0, _, _, _ | 1, _, _, _ => by simp only [generateFrom, drawChoices, pure_bind, run]
  | n+2, s, xs, h => by
    simp only [generateFrom, drawChoices, bind_assoc, pure_bind]
    congr 1
    funext j
    exact generateFrom_eq draw (n+1) (s+1) _ _

/-- A counter on the bounded-draw interface counts the iterations of the streaming
loop. Each such iteration performs exactly the single array swap in its body. -/
def countedDraw (pick : (n : Nat) → Nat → Fin (n+2)) (n : Nat) : StateM Nat (Fin (n+2)) :=
  fun count => (pick n count, count+1)

theorem generateFrom_count {α : Type} (pick : (n : Nat) → Nat → Fin (n+2)) : ∀ n s (xs : Array α) h count,
    ((generateFrom (countedDraw pick) n s xs h).run count).2 = count + (n-1)
  | 0, _, _, _, _ | 1, _, _, _, _ => rfl
  | n+2, s, xs, h, count => by
    change ((generateFrom (countedDraw pick) (n+1) (s+1) _ _).run (count+1)).2 = _
    rw [generateFrom_count pick]
    omega

theorem run_perm {α : Type} : ∀ (n) (c : Choices n) s (xs : Array α) h,
    (run n c s xs h).toList.Perm xs.toList
  | 0, _, _, _, _ | 1, _, _, _, _ => .refl _
  | n+2, (_j,t), s, _xs, _h => (run_perm (n+1) t (s+1) _ _).trans
      (Array.perm_iff_toList_perm.mp (Array.swap_perm ..))

private theorem frozen {α : Type} : ∀ (n) (c : Choices n) s (xs : Array α) h i,
    i < s → (run n c s xs h)[i]? = xs[i]?
  | 0, _, _, _, _, _, _ | 1, _, _, _, _, _, _ => rfl
  | n+2, (j,t), s, xs, h, i, hi => by
    rw [run, frozen (n+1) t _ _ _ _ (by omega), Array.getElem?_swap]
    split <;> try omega
    split <;> simp_all

private theorem first {α : Type} (n) (j : Fin (n+2)) (t : Choices (n+1))
    s (xs : Array α) h : (run (n+2) (j,t) s xs h)[s]? = some (xs[s+j.val]'(by
      have := j.isLt; omega)) := by
  rw [run, frozen (n+1) t _ _ _ _ (by omega), Array.getElem?_swap]
  split <;> simp_all

theorem run_injective {α : Type} : ∀ (n) s (xs : Array α) h,
    xs.toList.Nodup → Function.Injective (fun c => run n c s xs h)
  | 0, _, _, _, _ | 1, _, _, _, _ => fun a b _ => by cases a; cases b; rfl
  | n+2, s, xs, h, hd => by
    rintro ⟨i,c⟩ ⟨j,d⟩ eq
    have e := congrArg (fun a : Array α => a[s]?) eq
    simp only [first, Option.some.injEq] at e
    have ei := i.isLt
    have ej := j.isLt
    have same := (hd.getElem_inj_iff (i := s+i.val) (j := s+j.val)
      (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using e)
    have : i = j := Fin.ext (by omega)
    subst j
    congr 1
    apply run_injective (n+1) (s+1) _ _ _ eq
    exact (Array.perm_iff_toList_perm.mp (Array.swap_perm ..)).nodup_iff.mpr hd

/-- Exhaustive product sample space, used only to specify the law. -/
def ensemble : (n : Nat) → List (Choices n)
  | 0 | 1 => [()]
  | n+2 => (List.finRange (n+2)).product (ensemble (n+1))

theorem ensemble_nodup : ∀ n, (ensemble n).Nodup
  | 0 | 1 => by exact List.nodup_singleton _
  | n+2 => (List.nodup_finRange _).product (ensemble_nodup (n+1))

theorem ensemble_length : ∀ n, (ensemble n).length = n.factorial
  | 0 | 1 => by decide
  | n+2 => by
    exact (List.length_product (List.finRange (n+2)) (ensemble (n+1))).trans (by
      simp [ensemble_length (n+1), Nat.factorial_succ (n+1)])

/-- On any fixed array of distinct IDs, the independent bounded choices produce each
permutation precisely once, with multiplicities as in the uniform-order analysis. -/
theorem uniform (xs : Array α) (hd : xs.toList.Nodup) :
    ((ensemble xs.size).map (fun c => (shuffle xs c).toList)).Perm xs.toList.permutations := by
  have inj : Function.Injective (fun c => (shuffle xs c).toList) :=
    fun _ _ eq => run_injective _ _ _ _ hd (Array.toList_inj.mp eq)
  apply List.Subperm.perm_of_length_le
  · apply List.subperm_of_subset ((ensemble_nodup _).map inj)
    intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    exact List.mem_permutations.mpr (run_perm _ c _ xs _)
  · simp [ensemble_length, List.length_permutations]

/-- The list monad enumerates equally weighted possibilities independently at each draw. -/
theorem drawChoices_finRange : ∀ n,
    drawChoices (fun k => List.finRange (k+2)) n = ensemble n
  | 0 | 1 => rfl
  | n+2 => by
    rw [drawChoices, drawChoices_finRange]
    change (List.finRange (n+2)).flatMap (fun j => (ensemble (n+1)).flatMap (fun t => [(j,t)])) = _
    simp only [← List.map_eq_flatMap]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem generate_uniform (xs : Array α) (hd : xs.toList.Nodup) :
    ((generate (fun k => List.finRange (k+2)) xs).map Array.toList).Perm xs.toList.permutations := by
  rw [generate, generateFrom_eq, drawChoices_finRange]
  simpa [List.bind_eq_flatMap, List.map_flatMap, ← List.map_eq_flatMap, Function.comp_def, shuffle] using uniform xs hd

end Seidel.Shuffle
