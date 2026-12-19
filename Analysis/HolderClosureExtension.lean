module
public import HolderDerivativeComposition
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! An actual Holder field has a genuine extension to the closure with EXACTLY
the same exponent and constant. The extension is constructed through Mathlib's
complete uniform-space extension on the true dense inclusion. Its actual
continuous values agree on the original set; the bound passes through the
closure of the product. This is a vector-field extension, not a scalar gradient
or ambient scalar extension claim. Codex AI;
Mathlib uniform extension and closure-order proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_holder_extension_to_closure
    {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [CompleteSpace F]
    (f : X → F) (S : Set X) (C a : ℝ≥0) (ha : 0 < a)
    (hHolder : HolderOnWith C a f S) :
    ∃ g : X → F,ContinuousOn g (closure S) ∧ EqOn g f S ∧
      HolderOnWith C a g (closure S) := by
  classical
  let i : S → closure S := Set.inclusion subset_closure
  have hInd : IsUniformInducing i :=
    (isUniformEmbedding_set_inclusion (show S ⊆ closure S from subset_closure)).isUniformInducing
  have hDense : DenseRange i := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  let hDenseInd := hInd.isDenseInducing hDense
  let fS : S → F := fun x => f x
  have hUniform : UniformContinuous fS := (hHolder.uniformContinuousOn ha).restrict
  let extC : closure S → F := hDenseInd.extend fS
  have hExt : UniformContinuous extC :=
    uniformContinuous_uniformly_extend hInd hDense hUniform
  have hExtEq (x : S) : extC (i x) = f x :=
    uniformly_extend_of_ind hInd hDense hUniform x
  let g : X → F := fun x => if hx : x ∈ closure S then extC ⟨x,hx⟩ else 0
  have hCont : ContinuousOn g (closure S) := by
    apply continuousOn_iff_continuous_restrict.mpr
    have he : (closure S).domRestrict g = extC := by
      funext x
      change g (x : X) = extC x
      simp only [g,dif_pos x.property]
    rw [he]
    exact hExt.continuous
  have hEq : EqOn g f S := by
    intro x hx
    have he := hExtEq ⟨x,hx⟩
    simpa only [g,dif_pos (subset_closure hx)] using he
  have hLeft : ContinuousOn (fun p : X×X => ‖g p.1-g p.2‖) (closure S ×ˢ closure S) :=
    ((hCont.comp continuousOn_fst (fun _ hp => hp.1)).sub
      (hCont.comp continuousOn_snd (fun _ hp => hp.2))).norm
  have hRight : Continuous (fun p : X×X => (C : ℝ)*dist p.1 p.2^(a : ℝ)) :=
    continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const
      (fun _ => Or.inr a.coe_nonneg))
  have hBound : ∀ p ∈ S ×ˢ S,‖g p.1-g p.2‖ ≤ (C : ℝ)*dist p.1 p.2^(a : ℝ) := by
    intro p hp
    rw [hEq hp.1,hEq hp.2]
    simpa only [dist_eq_norm] using hHolder.dist_le hp.1 hp.2
  refine ⟨g,hCont,hEq,?_⟩
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hp : (x,y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  exact ContinuousWithinAt.closure_le hp
    ((hLeft (x,y) ⟨hx,hy⟩).mono (Set.prod_mono subset_closure subset_closure))
    hRight.continuousAt.continuousWithinAt hBound

end WeightedCalderon.CriticalRegularity
