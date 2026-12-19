module

public import NativeTensorDistributionProjection

/-! Uniform finite-order estimates in BOTH genuine tensor test factors.
The actual product distribution's finite order is chosen on K times L BEFORE
either varying factor. Constants depend only on the finite jet order and the
given distribution/fixed supports. No source-to-jet continuity certificate is
assumed. This strengthens the fixed-pole estimate by an actual bilinear
finite-seminorm estimate.
Codex AI. The product/projection calculus and supported test
constructions adapt Codex AI's separately reviewed proofs.
Mathlib higher Leibniz, compact seminorms and native distributions: Apache-2.0. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def tensorPairCompact (K : Compacts E) (L : Compacts F) : Compacts (E × F) :=
  ⟨(K : Set E) ×ˢ (L : Set F), K.isCompact.prod L.isCompact⟩

def compactPairTensorTest (K : Compacts E) (L : Compacts F)
    (φ : 𝓓_{K}(E,ℝ)) (f : 𝓓_{L}(F,ℝ)) :
    𝓓_{tensorPairCompact K L}(E × F,ℝ) := by
  refine ⟨fun z => φ z.1 * f z.2,
    (φ.contDiff.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd), ?_⟩
  intro z hz
  change φ z.1 * f z.2 = 0
  by_cases hx : z.1 ∈ (K : Set E)
  · have hy : z.2 ∉ (L : Set F) := fun h => hz ⟨hx,h⟩
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (f.tsupport_subset h)), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), zero_mul]

theorem tensorPairCompact_subset (S : Opens E) (U : Opens F)
    (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (L : Compacts F) (hLU : (L : Set F) ⊆ (U : Set F)) :
    (tensorPairCompact K L : Set (E × F)) ⊆ (nativeProductDomain S U : Set (E × F)) :=
  fun _ hz => ⟨hKS hz.1,hLU hz.2⟩

theorem compactPairTensorTest_native_eq (S : Opens E) (U : Opens F)
    (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (L : Compacts F) (hLU : (L : Set F) ⊆ (U : Set F))
    (φ : 𝓓_{K}(E,ℝ)) (f : 𝓓_{L}(F,ℝ)) :
    TestFunction.ofSupportedIn (tensorPairCompact_subset S U K hKS L hLU)
      (compactPairTensorTest K L φ f) =
      nativeTensorTest S U (TestFunction.ofSupportedIn hKS φ)
        (TestFunction.ofSupportedIn hLU f) := by
  ext z
  rfl

theorem exists_uniform_pair_tensor_jet_bound
    (K : Compacts E) (L : Compacts F) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (φ : 𝓓_{K}(E,ℝ)) (f : 𝓓_{L}(F,ℝ)) (M : ℝ), 0 ≤ M →
        (∀ j ≤ r, ∀ x ∈ (K : Set E),
          ‖iteratedFDeriv ℝ j (φ : E → ℝ) x‖ ≤ M) →
        ∀ i ≤ r, ∀ z ∈ (tensorPairCompact K L : Set (E × F)),
          ‖iteratedFDeriv ℝ i (compactPairTensorTest K L φ f : E × F → ℝ) z‖ ≤
            B*M*((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ F ℝ ⊤ L)) f := by
  let c (i : Fin (r+1)) : ℝ :=
    ∑ j ∈ Finset.range ((i : ℕ)+1), ((i : ℕ).choose j : ℝ)
  let D : ℝ := ∑ i : Fin (r+1), c i
  have hc : ∀ i : Fin (r+1), 0 ≤ c i := by
    intro i
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hc i)
  refine ⟨D,hD,?_⟩
  intro φ f M hM hφ i hi z hz
  let N := ((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ F ℝ ⊤ L)) f
  have hN : 0 ≤ N := apply_nonneg _ _
  let P : E × F →L[ℝ] E := ContinuousLinearMap.fst ℝ E F
  let Q : E × F →L[ℝ] F := ContinuousLinearMap.snd ℝ E F
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one (by
    intro t
    change ‖t.1‖ ≤ 1*‖t‖
    simpa only [one_mul] using norm_fst_le t)
  have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one (by
    intro t
    change ‖t.2‖ ≤ 1*‖t‖
    simpa only [one_mul] using norm_snd_le t)
  have hφjet : ∀ j ≤ i, ‖iteratedFDeriv ℝ j ((φ : E → ℝ) ∘ P) z‖ ≤ M := by
    intro j hj
    exact (norm_iteratedFDeriv_comp_CLM_le P hP φ φ.contDiff j z).trans
      (hφ j (hj.trans hi) z.1 hz.1)
  have hfjet : ∀ j ≤ i, ‖iteratedFDeriv ℝ j ((f : F → ℝ) ∘ Q) z‖ ≤ N := by
    intro j hj
    exact (norm_iteratedFDeriv_comp_CLM_le Q hQ f f.contDiff j z).trans
      (supportedTest_jet_le_finiteSup L r j (hj.trans hi) f z.2)
  let k : Fin (r+1) := ⟨i,by omega⟩
  have hcD : c k ≤ D :=
    Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ k)
  change ‖iteratedFDeriv ℝ i
    (fun t => ((φ : E → ℝ) ∘ P) t * ((f : F → ℝ) ∘ Q) t) z‖ ≤ D*M*N
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j ((φ : E → ℝ) ∘ P) z‖ *
        ‖iteratedFDeriv ℝ (i-j) ((f : F → ℝ) ∘ Q) z‖ :=
      norm_iteratedFDeriv_mul_le
        (φ.contDiff.comp P.contDiff) (f.contDiff.comp Q.contDiff) z (by simp)
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ)*M*N := by
      apply Finset.sum_le_sum
      intro j hj
      have hji : j ≤ i := by
        have := Finset.mem_range.mp hj
        omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hφjet j hji) (Nat.cast_nonneg _))
        (hfjet (i-j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hM)
    _ = c k*M*N := by simp only [c,k,Finset.sum_mul]
    _ ≤ D*M*N := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcD hM) hN

theorem exists_uniform_native_tensor_projection_finite_order_bound
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (L : Compacts F) (hLU : (L : Set F) ⊆ (U : Set F)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓓_{L}(F,ℝ)) (φ : 𝓓_{K}(E,ℝ)) (M : ℝ), 0 ≤ M →
        (∀ i ≤ r, ∀ x ∈ (K : Set E),
          ‖iteratedFDeriv ℝ i (φ : E → ℝ) x‖ ≤ M) →
        ‖nativeTensorProjection S U T (TestFunction.ofSupportedIn hLU f)
          (TestFunction.ofSupportedIn hKS φ)‖ ≤
          (C*((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ F ℝ ⊤ L)) f)*M := by
  obtain ⟨r,C,hC,hbound⟩ := exists_compact_distribution_pointwise_jet_bound
    (nativeProductDomain S U) T (tensorPairCompact K L)
      (tensorPairCompact_subset S U K hKS L hLU)
  obtain ⟨D,hD,hjet⟩ := exists_uniform_pair_tensor_jet_bound K L r
  refine ⟨r,C*D,mul_nonneg hC hD,?_⟩
  intro f φ M hM hφ
  let N := ((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ F ℝ ⊤ L)) f
  have hN : 0 ≤ N := apply_nonneg _ _
  rw [nativeTensorProjection_apply, ← compactPairTensorTest_native_eq S U K hKS L hLU φ f]
  have hb := hbound (compactPairTensorTest K L φ f) (D*M*N)
    (mul_nonneg (mul_nonneg hD hM) hN) (hjet φ f M hM hφ)
  have he : C*(D*M*N) = ((C*D)*N)*M := by ring
  rw [he] at hb
  exact hb

end WeightedCalderon.DistributionRegularity
end
