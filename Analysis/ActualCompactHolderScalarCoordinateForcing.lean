module
public import ActualRealHolderExtension
public import ActualCompactCoordinateDivergenceSourceOnOpen
public import ActualCoordinatePrimitiveCompactHolder
public import SourceExtension
import Mathlib.Tactic
/-! A scalar Holder reading on a compact domain closure constructs a genuine
L2 divergence forcing on ANY open domain inside it. McShane extension, the
literal coordinate primitive, plateau cutoff and all-H10 IBP are derived.
There is no source derivative or supplied ambient extension. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_compact_holder_scalar_coordinate_forcing
    {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (m+1)))) (hΩ : IsOpen Ω)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hΩK : Ω⊆K)
    (i : Fin (m+1)) (f0 : DerivLp (m+1) 2 Ω)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf0 : (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] f)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1) (hf : HolderOnWith M γ f K) :
    ∃ (F : DerivLp (m+1) 2 Ω)
      (Fread : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (C : ℝ≥0),
      (F : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] Fread ∧
      Continuous Fread ∧ HolderOnWith C γ Fread K ∧
      ∀ V : H10SpaceOn (m+1) Ω,
        ⟪F,derivCoordCLM i V⟫_ℝ=⟪f0,baseCoordCLM V⟫_ℝ := by
  classical
  letI : Fact (0<m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨fext,hExtHolder,hExtCont,hExt⟩ :=
    exists_actual_real_holder_extension K f M γ
      (by exact_mod_cast hγ0) (by exact_mod_cast hγ1) hf
  obtain ⟨C,hPrimitive⟩ :=
    exists_actual_coordinate_primitive_holder_on_compact i K hK fext hExtCont
      hγ1 hExtHolder
  obtain ⟨χ,Vχ,hχ,hχc,hχU,hVχ,hKVχ,hVχU,hOne,hRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      K univ hK isOpen_univ (subset_univ _)
  let ξ : TestFunction (⊤ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin (m+1)))) ℝ (⊤ : ℕ∞) :=
    ⟨χ,hχ,hχc,subset_univ _⟩
  have hOneK (x : EuclideanSpace ℝ (Fin (m+1))) (hx : x∈K) : ξ x=1 :=
    hOne (hKVχ hx)
  have hDerZero (x : EuclideanSpace ℝ (Fin (m+1))) (hx : x∈K) :
      PDE.partialDeriv i ξ.toFun x=0 := by
    have hEq : ξ.toFun =ᶠ[𝓝 x] (fun _ : EuclideanSpace ℝ (Fin (m+1)) => (1:ℝ)) := by
      filter_upwards [hVχ.mem_nhds (hKVχ hx)] with y hy
      exact hOne hy
    have hd : HasFDerivAt ξ.toFun
        (0 : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq hEq
    simp only [PDE.partialDeriv,hd.fderiv,ContinuousLinearMap.zero_apply]
  obtain ⟨F,g,hF,hg,hWeak⟩ :=
    exists_actual_compact_coordinate_divergence_source_on_open Ω hΩ i fext hExtCont ξ
  have hMem : ∀ᵐ x ∂domainMeasure (m+1) Ω,x∈Ω :=
    ae_restrict_mem hΩ.measurableSet
  have hgf : g=f0 := by
    apply Lp.ext
    filter_upwards [hg,hf0,hMem] with x hgx hfx hx
    rw [hOneK x (hΩK hx),hDerZero x (hΩK hx),one_mul,zero_mul,add_zero] at hgx
    exact hgx.trans ((hExt (hΩK hx)).trans hfx.symm)
  let Fread := fun x => -actualCoordinatePrimitive i fext x
  have hRead : (F : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] Fread := by
    filter_upwards [hF,hMem] with x hfx hx
    simpa only [Fread,hOneK x (hΩK hx),one_mul] using hfx
  refine ⟨F,Fread,C,hRead,(actualCoordinatePrimitive_continuous i fext hExtCont).neg,?_,?_⟩
  · intro x hx y hy
    simpa only [Fread,edist_neg_neg] using hPrimitive x hx y hy
  · intro V
    simpa only [hgf] using hWeak V

end WeightedCalderon.CriticalRegularity
