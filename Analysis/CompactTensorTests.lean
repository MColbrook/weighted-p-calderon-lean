module

public import NativeTensorTests

/-! Actual fixed-support tensor tests and their DERIVED finite jet bounds in
one finite source-seminorm budget. Fixed pole test data are genuine compact
native tests. No distribution or tensor-continuity bound is an input.
AI-author Codex AI; actual compact product/projection jet
bounds and Mathlib supported test seminorms are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def tensorSourceCompact (K : Compacts E) {U : Opens F} (f : 𝓓(U,ℝ)) : Compacts (E × F) :=
  ⟨(K : Set E) ×ˢ tsupport (f : F → ℝ),K.isCompact.prod f.hasCompactSupport⟩

def compactTensorTest (K : Compacts E) {U : Opens F} (f : 𝓓(U,ℝ))
    (φ : 𝓓_{K}(E,ℝ)) : 𝓓_{tensorSourceCompact K f}(E × F,ℝ) := by
  refine ⟨fun z => φ z.1*f z.2,
    (φ.contDiff.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd),?_⟩
  intro z hz
  change φ z.1*f z.2 = 0
  by_cases hx : z.1 ∈ (K : Set E)
  · have hy : z.2 ∉ tsupport (f : F → ℝ) := fun h => hz ⟨hx,h⟩
    rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  · have hφ : φ z.1 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
    rw [hφ,zero_mul]

theorem tensorSourceCompact_subset (S : Opens E) (U : Opens F)
    (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E)) (f : 𝓓(U,ℝ)) :
    (tensorSourceCompact K f : Set (E × F)) ⊆ (nativeProductDomain S U : Set (E × F)) :=
  fun _ hz => ⟨hKS hz.1,f.tsupport_subset hz.2⟩

theorem compactTensorTest_native_eq (S : Opens E) (U : Opens F)
    (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (f : 𝓓(U,ℝ)) (φ : 𝓓_{K}(E,ℝ)) :
    TestFunction.ofSupportedIn (tensorSourceCompact_subset S U K hKS f)
      (compactTensorTest K f φ) =
      nativeTensorTest S U (TestFunction.ofSupportedIn hKS φ) f := by
  ext z
  rfl

theorem exists_compact_tensor_test_jet_bound
    (K : Compacts E) (U : Opens F) (f : 𝓓(U,ℝ)) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : 𝓓_{K}(E,ℝ), ∀ i ≤ r,
      ∀ z ∈ (tensorSourceCompact K f : Set (E × F)),
        ‖iteratedFDeriv ℝ i (compactTensorTest K f φ : E × F → ℝ) z‖ ≤
          B*((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ := by
  let c : E × F → ℝ := fun z => f z.2
  have hc : ContDiff ℝ ∞ c := f.contDiff.comp contDiff_snd
  have hb : ∀ i : Fin (r+1), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (b : E × F → ℝ), ContDiff ℝ ∞ b →
        ∀ M : ℝ, 0 ≤ M → ∀ z ∈ (tensorSourceCompact K f : Set (E × F)),
          (∀ j ≤ (i : ℕ), ‖iteratedFDeriv ℝ j b z‖ ≤ M) →
          ‖iteratedFDeriv ℝ (i : ℕ) (fun y => c y*b y) z‖ ≤ B*M := by
    intro i
    exact exists_compact_product_jet_bound_general (tensorSourceCompact K f)
      (tensorSourceCompact K f).isCompact c hc (i : ℕ)
  choose B hB hbound using hb
  let D : ℝ := ∑ i : Fin (r+1), B i
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hB i)
  refine ⟨D,hD,?_⟩
  intro φ i hi z hz
  let M := ((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ
  have hM : 0 ≤ M := apply_nonneg _ _
  let P : E × F →L[ℝ] E := ContinuousLinearMap.fst ℝ E F
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one (by
    intro z
    change ‖z.1‖ ≤ 1*‖z‖
    simpa only [one_mul] using norm_fst_le z)
  have hjet : ∀ j ≤ i, ‖iteratedFDeriv ℝ j ((φ : E → ℝ) ∘ P) z‖ ≤ M := by
    intro j hj
    exact (norm_iteratedFDeriv_comp_CLM_le P hP φ φ.contDiff j z).trans
      (supportedTest_jet_le_finiteSup K r j (hj.trans hi) φ z.1)
  let k : Fin (r+1) := ⟨i,by omega⟩
  have he : (compactTensorTest K f φ : E × F → ℝ) =
      fun y => c y*((φ : E → ℝ) ∘ P) y := by
    funext y
    exact mul_comm _ _
  rw [he]
  have hmain := hbound k ((φ : E → ℝ) ∘ P) (φ.contDiff.comp P.contDiff)
    M hM z hz hjet
  have hBD : B k ≤ D := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ k)
  exact hmain.trans (mul_le_mul_of_nonneg_right hBD hM)

end WeightedCalderon.DistributionRegularity
end
