module
public import ActualCompactNativeFiniteForcing
/-! A genuine finite family of local forcing models with ONE common open
matching room. The compact scalar cutoffs, full native finite graphs and
all derivative readings are constructed before comparison with the original
L2 loads. No extra native forcing regularity is supplied.
Codex AI; attributed project/PDEAtlas finite scalar graph proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ContDiff ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_common_local_native_finite_forcing_family
    {n k : ℕ} {Ω : Set (ℝ^n)} {I : Type*} [Fintype I]
    (F : I → DerivLp n 2 Ω) (f : I → ℝ^n → ℝ)
    (hf : ∀ i,ContDiff ℝ k (f i))
    (K O : Set (ℝ^n)) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hF : ∀ i,∀ᵐ x ∂domainMeasure n Ω,x∈O → F i x=f i x) :
    ∃ (V : Set (ℝ^n)) (q : I → ℝ^n → ℝ) (U : I → W^{k,2}(Ω)),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧
      (∀ i,ContDiff ℝ k (q i) ∧ HasCompactSupport (q i) ∧
        tsupport (q i) ⊆ O ∧ EqOn (q i) (f i) V) ∧
      (∀ i (α : DerivIndex n k),
        (wkpCoordinateCLM α (U i) : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
          fun x => iteratedPartialDeriv (n := n) α.toList (q i) x) ∧
      (∀ i,(wkpBaseCoordinateCLM (U i) : ℝ^n → ℝ)
        =ᵐ[domainMeasure n Ω] q i) ∧
      ∀ i,∀ᵐ x ∂domainMeasure n Ω,x∈V →
        (wkpBaseCoordinateCLM (U i) : ℝ^n → ℝ) x=F i x := by
  classical
  have hEx (i : I) :=
    exists_actual_local_native_finite_forcing (Ω := Ω) (f i) (hf i) K O hK hO hKO
  choose Vi q U hOpen hKVi hViO hq hqc hqO hEq hRead hBase using hEx
  let V := O ∩ (⋂ i : I,Vi i)
  have hV : IsOpen V := hO.inter (isOpen_iInter_of_finite hOpen)
  have hKV : K ⊆ V := fun x hx =>
    ⟨hKO hx,mem_iInter.mpr (fun i => hKVi i hx)⟩
  have hVO : V ⊆ O := inter_subset_left
  have hqEq (i : I) : EqOn (q i) (f i) V :=
    (hEq i).mono (fun x hx => mem_iInter.mp hx.2 i)
  refine ⟨V,q,U,hV,hKV,hVO,(fun i => ⟨hq i,hqc i,hqO i,hqEq i⟩),
    hRead,hBase,?_⟩
  intro i
  filter_upwards [hBase i,hF i] with x hbase hfx
  intro hx
  exact hbase.trans ((hqEq i hx).trans (hfx (hVO hx)).symm)

end WeightedCalderon.CriticalRegularity
