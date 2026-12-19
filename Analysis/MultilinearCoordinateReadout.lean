module
public import ClosedCoefficientSobolevLift
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! Actual finite coordinate readout and reconstruction of multilinear jets.
Finite basis expansion proves injectivity; the checked finite-dimensional
linear splitting theorem constructs a bounded reconstruction. Coordinate
smoothness therefore implies smoothness in the TRUE multilinear-map norm.
This is used to bound full mixed Poisson jets, not to define a surrogate jet.
Codex AI; Mathlib basis/multilinear/continuous inverse
proofs and attributed OpenAICalderon directional-word calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set
open WeightedCalderon.WeakProblem CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n k : ℕ} [NeZero n]

def multilinearCoordinateReadoutCLM :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ →L[ℝ]
      ((Fin k → Fin n) → ℝ) :=
  ContinuousLinearMap.pi (fun q : Fin k → Fin n =>
    actualMultilinearPointCLM (fun j => EuclideanSpace.single (q j) (1 : ℝ)))

theorem multilinearCoordinateReadoutCLM_apply
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ)
    (q : Fin k → Fin n) :
    multilinearCoordinateReadoutCLM F q =
      F (fun j => EuclideanSpace.single (q j) (1 : ℝ)) := rfl

theorem multilinearCoordinateReadoutCLM_injective :
    Function.Injective (multilinearCoordinateReadoutCLM (n := n) (k := k)) := by
  intro F G h
  ext v
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : v = fun j => ∑ i, B.repr (v j) i • B i :=
    funext fun j => (B.sum_repr (v j)).symm
  rw [hv,F.map_sum,G.map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [F.map_smul_univ,G.map_smul_univ]
  have he : F (fun j => EuclideanSpace.single (q j) (1 : ℝ)) =
      G (fun j => EuclideanSpace.single (q j) (1 : ℝ)) :=
    congrFun h q
  simpa only [B,EuclideanSpace.basisFun_apply] using
    congrArg (fun z : ℝ => (∏ j, B.repr (v j) (q j)) • z) he

theorem exists_multilinearCoordinateReconstruction :
    ∃ S : ((Fin k → Fin n) → ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ,
      Function.LeftInverse S (multilinearCoordinateReadoutCLM (n := n) (k := k)) :=
  ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    multilinearCoordinateReadoutCLM_injective

theorem contDiff_multilinear_of_coordinatewise
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P → ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ)
    (hF : ∀ q : Fin k → Fin n,
      ContDiff ℝ ∞ (fun t => F t (fun j => EuclideanSpace.single (q j) (1 : ℝ)))) :
    ContDiff ℝ ∞ F := by
  obtain ⟨S,hS⟩ := exists_multilinearCoordinateReconstruction (n := n) (k := k)
  have hread : ContDiff ℝ ∞
      (fun t => multilinearCoordinateReadoutCLM (F t)) :=
    contDiff_pi.mpr hF
  have he : F = S ∘ (fun t => multilinearCoordinateReadoutCLM (F t)) :=
    funext fun t => (hS (F t)).symm
  rw [he]
  exact S.contDiff.comp hread

private theorem actual_directionalWord_map_coordinate
    (b : List (Fin n)) (f : Space n → ℝ) :
    directionalWord (b.map (fun i => EuclideanSpace.single i (1 : ℝ))) f =
      PDE.iteratedPartialDeriv b f := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    simp only [List.map_cons,directionalWord,PDE.iteratedPartialDeriv,ih]
    rfl

theorem iteratedFDeriv_coordinate_eq_word
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (q : Fin k → Fin n) (x : Space n) :
    iteratedFDeriv ℝ k f x (fun j => EuclideanSpace.single (q j) (1 : ℝ)) =
      PDE.iteratedPartialDeriv (List.ofFn q) f x := by
  rw [← directionalWord_ofFn_eq_iteratedFDeriv hf]
  change directionalWord (List.ofFn
    ((fun i => EuclideanSpace.single i (1 : ℝ)) ∘ q)) f x = _
  rw [← List.map_ofFn,actual_directionalWord_map_coordinate]

end WeightedCalderon.DistributionRegularity
