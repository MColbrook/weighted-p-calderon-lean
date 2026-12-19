module
public import FiniteDirectionalJetHolder
public import PDE.FDeriv.Operators
import Mathlib.Tactic
/-! Actual C1 matrix first-coordinate derivatives inherit the unchanged
Holder exponent from the true first Frechet jet. Constants are derived,
including the order-zero directional readout; no derivative-reading budget
is supplied. Codex AI; Native's actual directional jet and norm identification. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_C1_matrix_first_coordinate_holder
    (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (g : Fin n→Fin n→E→ℝ) (hg : ∀ i j,ContDiff ℝ 1 (g i j))
    {CA γ : ℝ≥0} (hγ1 : γ≤1)
    (hTop : ∀ i j,HolderOnWith CA γ (iteratedFDeriv ℝ 1 (g i j)) K) :
    ∃ C : ℝ≥0,∀ k i j,HolderOnWith C γ (PDE.partialDeriv k (g i j)) K := by
  classical
  have hEach (k i j : Fin n) : ∃ C : ℝ≥0,
      HolderOnWith C γ (PDE.partialDeriv k (g i j)) K := by
    obtain ⟨C,_hCont,hD⟩ := exists_actual_finite_directional_top_jet_holder
      0 K hK hConv (g i j) (hg i j) (EuclideanSpace.single k 1) CA γ hγ1 (hTop i j)
    have hRead := (actual_holderOn_iteratedFDeriv_zero_iff
      (fun x => fderiv ℝ (g i j) x (EuclideanSpace.single k 1)) K C γ).mp hD
    exact ⟨C,hRead⟩
  choose C hC using hEach
  let M : ℝ≥0 := ∑ k,∑ i,∑ j,C k i j
  refine ⟨M,?_⟩
  intro k i j
  apply (hC k i j).mono_const
  apply le_trans (Finset.single_le_sum (f := fun j => C k i j)
    (fun j _ => show 0≤C k i j from zero_le) (Finset.mem_univ j))
  apply le_trans (Finset.single_le_sum (f := fun i => ∑ j,C k i j)
    (fun i _ => show 0≤(∑ j,C k i j : ℝ≥0) from zero_le) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun k => ∑ i,∑ j,C k i j)
    (fun k _ => show 0≤(∑ i,∑ j,C k i j : ℝ≥0) from zero_le) (Finset.mem_univ k)
end WeightedCalderon.CriticalRegularity
