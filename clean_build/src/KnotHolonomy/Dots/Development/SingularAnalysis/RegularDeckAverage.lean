import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckTestAction

/-! Actual finite averaging of full tensor/color regular-source tests over the
proved deck subgroup. No gauge trace or singular completion is chosen here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover

/-- A fixed finite enumeration of the already proved actual deck subgroup. -/
@[instance_reducible] def nativeDeckFintype {n : ℕ} (hn : n ≠ 0) : Fintype (deckSubgroup n) :=
  @Fintype.ofFinite (deckSubgroup n) (deckSubgroup_finite hn)

theorem regularDeckTestAction_smul (K : Representative) (ell : ℕ) (c : Circle)
    (a : ℝ) (F : nativeTubeSourceOpen K → RealForm) :
    regularDeckTestAction K ell c (a • F) = a • regularDeckTestAction K ell c F := by
  funext x
  exact map_smul (extendedDeckAction ell c⁻¹) a (F (nativeDeckRotation K c x))

theorem regularDeckTestAction_sum (K : Representative) (ell : ℕ) (c : Circle)
    {ι : Type*} (s : Finset ι) (F : ι → nativeTubeSourceOpen K → RealForm) :
    regularDeckTestAction K ell c (∑ i ∈ s,F i) = ∑ i ∈ s,regularDeckTestAction K ell c (F i) := by
  funext x
  simp only [regularDeckTestAction,Finset.sum_apply,map_sum]

/-- The average over the actual proved finite subgroup of normal cover roots. -/
def regularDeckAverage (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    (F : nativeTubeSourceOpen K → RealForm) : nativeTubeSourceOpen K → RealForm := by
  letI := nativeDeckFintype hn
  exact fun x => (Fintype.card (deckSubgroup n) : ℝ)⁻¹ •
    ∑ c : deckSubgroup n, regularDeckTestAction K ell c F x

theorem regularDeckAverage_eq (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    (F : nativeTubeSourceOpen K → RealForm) :
    letI := nativeDeckFintype hn
    regularDeckAverage K hn ell F = (Fintype.card (deckSubgroup n) : ℝ)⁻¹ •
      ∑ c : deckSubgroup n, regularDeckTestAction K ell c F := by
  funext x
  simp only [regularDeckAverage,Pi.smul_apply,Finset.sum_apply]

/-- Averaging produces exactly the full tensor/color equivariance used by the
constructed native test descent. -/
theorem regularDeckAverage_equivariant (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    (F : nativeTubeSourceOpen K → RealForm) :
    NativeTensorDeckEquivariant K n ell (regularDeckAverage K hn ell F) := by
  let := nativeDeckFintype hn
  apply (regularDeckTestAction_fixed_iff K n ell _).mp
  intro c hc
  let d : deckSubgroup n := ⟨c,hc⟩
  rw [regularDeckAverage_eq]
  rw [regularDeckTestAction_smul,regularDeckTestAction_sum]
  apply congrArg (fun G : nativeTubeSourceOpen K → RealForm => (Fintype.card (deckSubgroup n) : ℝ)⁻¹ • G)
  simp_rw [regularDeckTestAction_mul]
  exact Equiv.sum_comp (Equiv.mulLeft d) (fun a : deckSubgroup n => regularDeckTestAction K ell a F)

/-- A genuine equivariant field is fixed by the actual normalized average. -/
theorem regularDeckAverage_of_equivariant (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (F : nativeTubeSourceOpen K → RealForm) (hF : NativeTensorDeckEquivariant K n ell F) :
    regularDeckAverage K hn ell F = F := by
  let := nativeDeckFintype hn
  have hfixed := (regularDeckTestAction_fixed_iff K n ell F).mpr hF
  have hcard : (Fintype.card (deckSubgroup n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  funext x
  change (Fintype.card (deckSubgroup n) : ℝ)⁻¹ •
    ∑ c : deckSubgroup n, regularDeckTestAction K ell c F x = F x
  have ht (c : deckSubgroup n) : regularDeckTestAction K ell c F x = F x :=
    congrFun (hfixed c c.property) x
  simp_rw [ht]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hcard,one_smul]

/-- Genuine smoothness is retained by the finite sum of actual smooth deck actions. -/
theorem regularDeckAverage_contMDiff (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularDeckAverage K hn ell F) := by
  let := nativeDeckFintype hn
  change ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞
    (fun x => (Fintype.card (deckSubgroup n) : ℝ)⁻¹ • ∑ c : deckSubgroup n,regularDeckTestAction K ell c F x)
  have hg : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞
      (fun x => ∑ c : deckSubgroup n,regularDeckTestAction K ell c F x) := by
    apply contMDiff_finsetSum
    intro c _
    exact regularDeckTestAction_contMDiff K ell c F hF
  exact (contMDiff_const (I := sourceModel) (I' := 𝓘(ℝ,ℝ))
    (c := (Fintype.card (deckSubgroup n) : ℝ)⁻¹)).smul hg

/-- Compact support survives finite actual deck averaging. -/
theorem regularDeckAverage_hasCompactSupport (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (F : nativeTubeSourceOpen K → RealForm) (hF : HasCompactSupport F) :
    HasCompactSupport (regularDeckAverage K hn ell F) := by
  let := nativeDeckFintype hn
  have hcompact : IsCompact (⋃ c : deckSubgroup n, tsupport (regularDeckTestAction K ell c F)) :=
    isCompact_iUnion (fun c => regularDeckTestAction_hasCompactSupport K ell c F hF)
  apply HasCompactSupport.of_support_subset_isCompact hcompact
  intro x hx
  by_contra hnot
  have hz (c : deckSubgroup n) : regularDeckTestAction K ell c F x = 0 := by
    apply notMem_support.mp
    intro hh
    exact hnot (Set.mem_iUnion.mpr ⟨c,subset_tsupport _ hh⟩)
  apply hx
  change (Fintype.card (deckSubgroup n) : ℝ)⁻¹ • ∑ c : deckSubgroup n,regularDeckTestAction K ell c F x = 0
  simp only [hz,Finset.sum_const_zero,smul_zero]

/-- Averaging preserves the literal smaller-radius topological support condition. -/
theorem regularDeckAverage_tsupport_radius (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (F : nativeTubeSourceOpen K → RealForm) {R : ℝ}
    (hF : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R}) :
    tsupport (regularDeckAverage K hn ell F) ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R} := by
  let := nativeDeckFintype hn
  intro x hx
  by_contra hr
  have hz (c : deckSubgroup n) : regularDeckTestAction K ell c F =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hh => hr (regularDeckTestAction_tsupport_radius K ell c F hF hh))
  have ha : regularDeckAverage K hn ell F =ᶠ[𝓝 x] 0 := by
    filter_upwards [Filter.eventually_all.mpr hz] with y hy
    change (Fintype.card (deckSubgroup n) : ℝ)⁻¹ •
      ∑ c : deckSubgroup n, regularDeckTestAction K ell c F y = 0
    simp only [hy,Pi.zero_apply,Finset.sum_const_zero,smul_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr ha) hx

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
