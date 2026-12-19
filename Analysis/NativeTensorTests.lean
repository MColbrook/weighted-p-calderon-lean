module

public import TensorTestJetBounds

/-! Genuine native compact product tests phi(x)f(y), with exact support and
linearity. These are actual LF test elements on the product open set; no test
or projection certificate is an input. AI-author Codex AI;
Mathlib product calculus, support topology and native tests are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeProductDomain (S : Opens E) (U : Opens F) : Opens (E × F) :=
  ⟨(S : Set E) ×ˢ (U : Set F),S.isOpen.prod U.isOpen⟩

theorem tensorTest_tsupport_subset (φ : E → ℝ) (f : F → ℝ) :
    tsupport (fun z : E × F => φ z.1*f z.2) ⊆ tsupport φ ×ˢ tsupport f := by
  apply closure_minimal _ ((isClosed_tsupport φ).prod (isClosed_tsupport f))
  intro z hz
  refine ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩
  · intro h
    exact hz (by simp only [h,zero_mul])
  · intro h
    exact hz (by simp only [h,mul_zero])

def nativeTensorTest (S : Opens E) (U : Opens F) (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    𝓓(nativeProductDomain S U,ℝ) :=
  ⟨fun z => φ z.1*f z.2,
    (φ.contDiff.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd),
    ((φ.hasCompactSupport.prod f.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) (tensorTest_tsupport_subset φ f)),
    (fun z hz => ⟨φ.tsupport_subset ((tensorTest_tsupport_subset φ f hz).1),
      f.tsupport_subset ((tensorTest_tsupport_subset φ f hz).2)⟩)⟩

theorem nativeTensorTest_apply (S : Opens E) (U : Opens F)
    (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) (z : E × F) :
    nativeTensorTest S U φ f z = φ z.1*f z.2 := rfl

theorem nativeTensorTest_add_left (S : Opens E) (U : Opens F)
    (φ ψ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    nativeTensorTest S U (φ+ψ) f = nativeTensorTest S U φ f + nativeTensorTest S U ψ f := by
  ext z
  change (φ z.1+ψ z.1)*f z.2 = φ z.1*f z.2+ψ z.1*f z.2
  ring

theorem nativeTensorTest_smul_left (S : Opens E) (U : Opens F)
    (c : ℝ) (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    nativeTensorTest S U (c • φ) f = c • nativeTensorTest S U φ f := by
  ext z
  change (c*φ z.1)*f z.2 = c*(φ z.1*f z.2)
  ring

end WeightedCalderon.DistributionRegularity
end
