module
public import production_contract_full.StatementVocabulary
public import WeakDirichletWellposed
public import NonlinearDN
import Mathlib.Tactic

/-! Actual native bridges for the expanded Mathlib-only PalomarPaper vocabulary. Codex AI; the unchanged weak/DN arguments reuse the attributed checked v2 and geometric trace proofs. No Challenge is imported. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def toSourceDomain {n : ℕ} (D : SmoothBoundedDomain n) :
    WeightedCalderon.WeakProblem.SmoothBoundedDomain n :=
  ⟨D.carrier,D.nonempty,D.bounded,D.connected,D.smoothBoundary⟩

def ofSourceDomain {n : ℕ} (D : WeightedCalderon.WeakProblem.SmoothBoundedDomain n) :
    SmoothBoundedDomain n :=
  ⟨D.carrier,D.nonempty,D.bounded,D.connected,D.smoothBoundary⟩

theorem toSourceDomain_ofSourceDomain {n : ℕ}
    (D : WeightedCalderon.WeakProblem.SmoothBoundedDomain n) :
    toSourceDomain (ofSourceDomain D) = D := by cases D; rfl

theorem ofSourceDomain_toSourceDomain {n : ℕ} (D : SmoothBoundedDomain n) :
    ofSourceDomain (toSourceDomain D) = D := by cases D; rfl

theorem smoothBoundary_iff_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) :
    HasSmoothBoundary Ω ↔ WeightedCalderon.WeakProblem.HasSmoothBoundary Ω := Iff.rfl

theorem smoothWeight_iff_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (γ : Space n → ℝ) :
    SmoothPositiveWeight Ω γ ↔ WeightedCalderon.WeakProblem.SmoothPositiveWeight Ω γ := Iff.rfl

theorem weakGradient_iff_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (u : Space n → ℝ) (g : Space n → Space n) :
    HasWeakGradient Ω u g ↔ WeightedCalderon.WeakProblem.HasWeakGradient Ω u g := Iff.rfl

theorem memW1p_iff_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (u : Space n → ℝ) (g : Space n → Space n) :
    MemW1p Ω p u g ↔ WeightedCalderon.WeakProblem.MemW1p Ω p u g := by
  constructor
  · intro h; exact ⟨h.value_memLp,h.gradient_memLp,h.weakGradient⟩
  · intro h; exact ⟨h.value_memLp,h.gradient_memLp,h.weakGradient⟩

theorem zeroTrace_iff_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (u : Space n → ℝ) (g : Space n → Space n) :
    HasZeroTrace Ω p u g ↔ WeightedCalderon.WeakProblem.HasZeroTrace Ω p u g := Iff.rfl

theorem sameTrace_iff_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (u v : Space n → ℝ) (g h : Space n → Space n) :
    SameTrace Ω p u v g h ↔ WeightedCalderon.WeakProblem.SameTrace Ω p u v g h := Iff.rfl

theorem weakSolution_iff_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ u : Space n → ℝ) (g : Space n → Space n) :
    IsWeakSolution Ω p γ u g ↔ WeightedCalderon.WeakProblem.IsWeakSolution Ω p γ u g := by
  constructor
  · rintro ⟨hp,hmem,heq⟩
    refine ⟨hp,(memW1p_iff_source Ω p u g).mp hmem,?_⟩
    intro φ h hM hZ
    exact heq φ h ((memW1p_iff_source Ω p φ h).mpr hM) hZ
  · rintro ⟨hp,hmem,heq⟩
    refine ⟨hp,(memW1p_iff_source Ω p u g).mpr hmem,?_⟩
    intro φ h hM hZ
    exact heq φ h ((memW1p_iff_source Ω p φ h).mp hM) hZ

theorem dnPairing_eq_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (g h : Space n → Space n) :
    dnPairing Ω p γ g h = WeightedCalderon.WeakProblem.dnPairing Ω p γ g h := rfl

theorem weak_Dirichlet_wellposed {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (gf : Space n → Space n) (hf : MemW1p D.carrier p f gf) :
    ∃ (u : Space n → ℝ) (g : Space n → Space n),
      IsWeakSolution D.carrier p γ u g ∧ SameTrace D.carrier p u f g gf ∧
      ∀ (v : Space n → ℝ) (h : Space n → Space n),
        IsWeakSolution D.carrier p γ v h → SameTrace D.carrier p v f h gf →
          u =ᵐ[domainMeasure D.carrier] v ∧ g =ᵐ[domainMeasure D.carrier] h := by
  obtain ⟨u,g,hu,ht,huniq⟩ :=
    WeightedCalderon.WeakProblem.exists_unique_weakDirichlet_of_smoothWeight
      (toSourceDomain D) hn p hp γ hγ f gf ((memW1p_iff_source D.carrier p f gf).mp hf)
  refine ⟨u,g,(weakSolution_iff_source D.carrier p γ u g).mpr hu,ht,?_⟩
  intro v h hv hvtrace
  exact huniq v h ((weakSolution_iff_source D.carrier p γ v h).mp hv) hvtrace

theorem fluxPairDensity_eq_source {n : ℕ} (p : ℝ) (γ : Space n → ℝ)
    (g h : Space n → Space n) :
    fluxPairDensity p γ g h = WeakProblem.fluxPairDensity p γ g h := rfl

theorem energy_eq_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (p : ℝ) (γ : Space n → ℝ) (g : Space n → Space n) :
    energy Ω p γ g = WeakProblem.energy Ω p γ g := rfl

theorem exists_geometricDatum_of_sourceMemW1p
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (D : WeakProblem.SmoothBoundedDomain (m+1)) (hp : 1 < p)
    {f : Space (m+1) → ℝ} {gf : Space (m+1) → Space (m+1)}
    (hf : WeakProblem.MemW1p D.carrier p f gf) :
    ∃ F : WeakProblem.BoundaryData D p,
      WeakProblem.geometricTrace D hf = WeakProblem.boundaryValue D F := by
  letI := D.geometricAtlas
  have hreg : WeakProblem.HasFractionalBoundaryRegularity D
      (WeakProblem.geometricTrace D hf) := by
    apply (SobolevSpace.Trace.C1.Fractional.FiniteExponent.mem_range_traceLp_iff p hp _).mp
    exact ⟨hf.toAtlasSobolev,rfl⟩
  obtain ⟨F,hF⟩ := (WeakProblem.mem_range_boundaryValue_iff D _).mpr hreg
  exact ⟨F,hF.symm⟩

theorem sameNonlinearDN_iff_geometric_nonlinearDN_eq
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    (γ₁ γ₂ : Space (m+1) → ℝ)
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂) :
    SameNonlinearDN D.carrier p γ₁ γ₂ ↔
      WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ₁ hγ₁ =
        WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ₂ hγ₂ := by
  let Ds := toSourceDomain D
  have hγ₁s : WeakProblem.SmoothPositiveWeight Ds.carrier γ₁ := hγ₁
  have hγ₂s : WeakProblem.SmoothPositiveWeight Ds.carrier γ₂ := hγ₂
  constructor
  · intro hDN
    funext F
    apply ContinuousLinearMap.ext
    intro Φ
    obtain ⟨u₁,g₁,hu₁,ht₁,hEval₁⟩ :=
      WeakProblem.nonlinearDN_spec Ds hn hp γ₁ hγ₁s F
    obtain ⟨u₂,g₂,hu₂,ht₂,hEval₂⟩ :=
      WeakProblem.nonlinearDN_spec Ds hn hp γ₂ hγ₂s F
    let U := WeakProblem.boundaryLifting Ds hp F
    let T := WeakProblem.boundaryLifting Ds hp Φ
    have hU := WeakProblem.atlasSobolev_memW1p U
    have hT := WeakProblem.atlasSobolev_memW1p T
    have hSame₁ : WeakProblem.SameTrace Ds.carrier p
        u₁ (WeakProblem.atlasValue U) g₁ (WeakProblem.atlasGradient U) :=
      (WeakProblem.geometricTrace_eq_iff_sameTrace Ds hu₁.2.1 hU).mp
        (ht₁.trans (WeakProblem.geometricTrace_boundaryLifting Ds hp F).symm)
    have hSame₂ : WeakProblem.SameTrace Ds.carrier p
        u₂ (WeakProblem.atlasValue U) g₂ (WeakProblem.atlasGradient U) :=
      (WeakProblem.geometricTrace_eq_iff_sameTrace Ds hu₂.2.1 hU).mp
        (ht₂.trans (WeakProblem.geometricTrace_boundaryLifting Ds hp F).symm)
    have hPair := (hDN (WeakProblem.atlasValue U) (WeakProblem.atlasGradient U)
      ((memW1p_iff_source D.carrier p _ _).mpr hU)
      u₁ g₁ u₂ g₂ ((weakSolution_iff_source D.carrier p γ₁ u₁ g₁).mpr hu₁)
      ((sameTrace_iff_source D.carrier p _ _ _ _).mpr hSame₁)
      ((weakSolution_iff_source D.carrier p γ₂ u₂ g₂).mpr hu₂)
      ((sameTrace_iff_source D.carrier p _ _ _ _).mpr hSame₂)
      (WeakProblem.atlasValue T) (WeakProblem.atlasGradient T)
      ((memW1p_iff_source D.carrier p _ _).mpr hT)).2.2
    calc
      WeakProblem.nonlinearDN Ds hn hp γ₁ hγ₁s F Φ =
          WeakProblem.dnPairing Ds.carrier p γ₁ g₁ (WeakProblem.atlasGradient T) :=
        hEval₁ Φ (WeakProblem.atlasValue T) (WeakProblem.atlasGradient T) hT
          (WeakProblem.geometricTrace_boundaryLifting Ds hp Φ)
      _ = WeakProblem.dnPairing Ds.carrier p γ₂ g₂ (WeakProblem.atlasGradient T) := hPair
      _ = WeakProblem.nonlinearDN Ds hn hp γ₂ hγ₂s F Φ :=
        (hEval₂ Φ (WeakProblem.atlasValue T) (WeakProblem.atlasGradient T) hT
          (WeakProblem.geometricTrace_boundaryLifting Ds hp Φ)).symm
  · intro hMap
    intro f gf hf u₁ g₁ u₂ g₂ hu₁ ht₁ hu₂ ht₂ H hH hMemH
    have hfS := (memW1p_iff_source D.carrier p f gf).mp hf
    have hHS := (memW1p_iff_source D.carrier p H hH).mp hMemH
    have hu₁S := (weakSolution_iff_source D.carrier p γ₁ u₁ g₁).mp hu₁
    have hu₂S := (weakSolution_iff_source D.carrier p γ₂ u₂ g₂).mp hu₂
    have ht₁S := (sameTrace_iff_source D.carrier p u₁ f g₁ gf).mp ht₁
    have ht₂S := (sameTrace_iff_source D.carrier p u₂ f g₂ gf).mp ht₂
    obtain ⟨F,hF⟩ := exists_geometricDatum_of_sourceMemW1p Ds hp hfS
    obtain ⟨Φ,hΦ⟩ := exists_geometricDatum_of_sourceMemW1p Ds hp hHS
    have hTrace₁ := ((WeakProblem.geometricTrace_eq_iff_sameTrace Ds hu₁S.2.1 hfS).mpr ht₁S).trans hF
    have hTrace₂ := ((WeakProblem.geometricTrace_eq_iff_sameTrace Ds hu₂S.2.1 hfS).mpr ht₂S).trans hF
    refine ⟨?_,?_,?_⟩
    · exact WeakProblem.fluxPairDensity_integrable Ds.carrier p
        (WeakProblem.coefficientBound Ds hγ₁s) hp
        (WeakProblem.coefficientBound_nonneg Ds hγ₁s) γ₁ g₁ hH
        hγ₁s.aestronglyMeasurable (WeakProblem.coefficientBound_abs Ds hγ₁s)
        hu₁S.2.1.gradient_memLp hHS.gradient_memLp
    · exact WeakProblem.fluxPairDensity_integrable Ds.carrier p
        (WeakProblem.coefficientBound Ds hγ₂s) hp
        (WeakProblem.coefficientBound_nonneg Ds hγ₂s) γ₂ g₂ hH
        hγ₂s.aestronglyMeasurable (WeakProblem.coefficientBound_abs Ds hγ₂s)
        hu₂S.2.1.gradient_memLp hHS.gradient_memLp
    · calc
        dnPairing D.carrier p γ₁ g₁ hH =
            WeakProblem.nonlinearDN Ds hn hp γ₁ hγ₁s F Φ :=
          (WeakProblem.nonlinearDN_apply Ds hn hp hγ₁s hu₁S F hTrace₁ Φ hHS hΦ).symm
        _ = WeakProblem.nonlinearDN Ds hn hp γ₂ hγ₂s F Φ :=
          congrArg (fun N => N F Φ) hMap
        _ = dnPairing D.carrier p γ₂ g₂ hH :=
          WeakProblem.nonlinearDN_apply Ds hn hp hγ₂s hu₂S F hTrace₂ Φ hHS hΦ


end PalomarPaper
end
