import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold ComplexConjugate InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalRegularNormalIsUniquelyDeterminedByItsActualPhysicalQuotient

variable {K : Representative}

private abbrev NormalEquivalenceFamily (d : ImmersedDisk K) :=
  ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
    ProperNormal d p ≃L[ℝ] ImmersedNormal d p

private abbrev NormalSectionFamily (d : ImmersedDisk K) :=
  ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
    ProperNormal d p

/-- Both reads use the actual immersed tangent quotient. -/
private def HasPhysicalReading (d : ImmersedDisk K)
    (L : NormalEquivalenceFamily d) (S : NormalSectionFamily d) : Prop :=
  ∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
    (∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      L p hp ((properTangentImage d p).mkQ v) =
        (immersedTangentImage d p).mkQ (blowdownDifferential d p v)) ∧
    L p hp (S p hp) = (immersedTangentImage d p).mkQ (positiveVector d p)

/-- The representative evaluations determine the quotient equivalence by
surjectivity of the actual quotient map, without choosing a complement. -/
private theorem same_equivalence_on_the_actual_quotient
    (d : ImmersedDisk K) (L L' : NormalEquivalenceFamily d)
    (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map)
    (hL : ∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      L p hp ((properTangentImage d p).mkQ v) =
        (immersedTangentImage d p).mkQ (blowdownDifferential d p v))
    (hL' : ∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      L' p hp ((properTangentImage d p).mkQ v) =
        (immersedTangentImage d p).mkQ (blowdownDifferential d p v)) :
    L' p hp = L p hp := by
  apply ContinuousLinearEquiv.ext
  funext ξ
  obtain ⟨v, rfl⟩ := (properTangentImage d p).mkQ_surjective ξ
  exact (hL' v).trans (hL v).symm

/-- The fixed equivalence and the same positive column determine the section. -/
private theorem same_section_over_the_actual_equivalence
    (d : ImmersedDisk K) (L L' : NormalEquivalenceFamily d)
    (S S' : NormalSectionFamily d)
    (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map)
    (hLL : L' p hp = L p hp)
    (hS : L p hp (S p hp) = (immersedTangentImage d p).mkQ (positiveVector d p))
    (hS' : L' p hp (S' p hp) = (immersedTangentImage d p).mkQ (positiveVector d p)) :
    S' p hp = S p hp := by
  apply (L p hp).injective
  rw [hLL] at hS'
  exact hS'.trans hS.symm

private theorem same_family_of_actual_physical_readings
    (d : ImmersedDisk K) (L L' : NormalEquivalenceFamily d)
    (S S' : NormalSectionFamily d)
    (hL : HasPhysicalReading d L S) (hL' : HasPhysicalReading d L' S') :
    ∀ p hp, L' p hp = L p hp ∧ S' p hp = S p hp := by
  intro p hp
  have hLL := same_equivalence_on_the_actual_quotient d L L' p hp
    (hL p hp).1 (hL' p hp).1
  exact ⟨hLL, same_section_over_the_actual_equivalence d L L' S S' p hp
    hLL (hL p hp).2 (hL' p hp).2⟩

/-- An arbitrary actual normal representative is compared against the
section by testing the same representative in the physical quotient. -/
private theorem representative_reads_the_same_section
    (d : ImmersedDisk K) (L : NormalEquivalenceFamily d) (S : NormalSectionFamily d)
    (h : HasPhysicalReading d L S)
    (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map)
    (v : TangentSpace (𝓡∂ 4) (globalProperTransform d p)) :
    (properTangentImage d p).mkQ v = S p hp ↔
      (immersedTangentImage d p).mkQ (blowdownDifferential d p v) =
        (immersedTangentImage d p).mkQ (positiveVector d p) := by
  constructor
  · intro hv
    calc
      _ = L p hp ((properTangentImage d p).mkQ v) := ((h p hp).1 v).symm
      _ = L p hp (S p hp) := congrArg (fun ξ : ProperNormal d p => L p hp ξ) hv
      _ = _ := (h p hp).2
  · intro hv
    apply (L p hp).injective
    exact ((h p hp).1 v).trans (hv.trans (h p hp).2.symm)

/-- The physical test is insensitive to representatives on both sides,
including representatives that are not tangent to a branch chart. -/
private theorem same_representatives_read_by_the_actual_blowdown
    (d : ImmersedDisk K) (L : NormalEquivalenceFamily d) (S : NormalSectionFamily d)
    (h : HasPhysicalReading d L S)
    (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map)
    (v z : TangentSpace (𝓡∂ 4) (globalProperTransform d p)) :
    (properTangentImage d p).mkQ v = (properTangentImage d p).mkQ z ↔
      (immersedTangentImage d p).mkQ (blowdownDifferential d p v) =
        (immersedTangentImage d p).mkQ (blowdownDifferential d p z) := by
  constructor
  · intro hv
    calc
      _ = L p hp ((properTangentImage d p).mkQ v) := ((h p hp).1 v).symm
      _ = L p hp ((properTangentImage d p).mkQ z) :=
        congrArg (fun ξ : ProperNormal d p => L p hp ξ) hv
      _ = _ := (h p hp).1 z
  · intro hv
    apply (L p hp).injective
    exact ((h p hp).1 v).trans (hv.trans ((h p hp).1 z).symm)

/-- Pointwise equality implies equality of the dependent families themselves. -/
private theorem same_actual_dependent_families
    (d : ImmersedDisk K) (L L' : NormalEquivalenceFamily d)
    (S S' : NormalSectionFamily d)
    (h : ∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
      L' p hp = L p hp ∧ S' p hp = S p hp) :
    L' = L ∧ S' = S := by
  constructor
  · funext p hp
    exact (h p hp).1
  · funext p hp
    exact (h p hp).2

theorem the_same_actual_regular_normal_and_equivalence_are_uniquely_determined :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let PT := fun p : PuncturedSource d =>
    LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
  let IT := fun p : PuncturedSource d =>
    LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
  let D := fun p : PuncturedSource d =>
    mvfderiv (𝓡∂ 4) (globalBlowdown d) (globalProperTransform d p)
  let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
  ∃ (L : ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
        (TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ PT p) ≃L[ℝ] (E4 ⧸ IT p))
    (S : ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
        TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ PT p),
    (∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
      (∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
        L p hp ((PT p).mkQ v) = (IT p).mkQ (D p v)) ∧
      L p hp (S p hp) = (IT p).mkQ (F (p : E2) (basis2 0)) ∧ S p hp ≠ 0) ∧
    (∀ (y : ActualDoublePoint d) (b : Bool) (u : ℂ),
      u ∈ (sourceSheetComplexChart d y b).target → u ≠ 0 →
      let s := disjointDoublePointSites d y
      let p := (sourceSheetComplexChart d y b).symm u
      let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
      let e := ((sheetComplexChart b).subtypeRestr
        ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
        (globalLocalSiteInclusion_isOpenEmbedding d y)
      let g := fun q : ℂ × ℂ => e.symm (A q)
      let C := fun q : ℂ × ℂ => normalizedSiteChart s (complexFour (if b then A q else q))
      let J := fderiv ℝ C (u, 0)
      let h := (J.inverse (F (p : E2) (basis2 0))).2
      let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u, 0)
      ∀ (hp : d.map (p : E2) ∉ doubleImages d.map),
        g (u, 0) = globalProperTransform d p ∧
        (∀ v : ℂ × ℂ, D p (E v) = fderiv ℝ (globalBlowdown d ∘ g) (u, 0) v) ∧
        ∀ w : ℂ, (PT p).mkQ (E (0, w)) = S p hp ↔ w = u⁻¹ * h) ∧
    (∀ (L' : ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
          (TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ PT p) ≃L[ℝ] (E4 ⧸ IT p))
       (S' : ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
          TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ PT p),
      (∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
        (∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
          L' p hp ((PT p).mkQ v) = (IT p).mkQ (D p v)) ∧
        L' p hp (S' p hp) = (IT p).mkQ (F (p : E2) (basis2 0))) →
      (∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
        L' p hp = L p hp ∧ S' p hp = S p hp) ∧ L' = L ∧ S' = S) ∧
    ∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
      (∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
        (PT p).mkQ v = S p hp ↔
          (IT p).mkQ (D p v) = (IT p).mkQ (F (p : E2) (basis2 0))) ∧
      ∀ v z : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
        (PT p).mkQ v = (PT p).mkQ z ↔ (IT p).mkQ (D p v) = (IT p).mkQ (D p z) := by
  intro K d PT IT D F
  obtain ⟨L, S, Hreg, Hbranch⟩ :=
    the_same_actual_global_regular_normal_is_read_on_both_original_branches d
  have Hphysical : HasPhysicalReading d L S :=
    fun p hp => ⟨(Hreg p hp).1, (Hreg p hp).2.1⟩
  refine ⟨L, S, Hreg, Hbranch, ?_, ?_⟩
  · intro L' S' Hphysical'
    have h := same_family_of_actual_physical_readings d L L' S S' Hphysical Hphysical'
    exact ⟨h, same_actual_dependent_families d L L' S S' h⟩
  · intro p hp
    exact ⟨representative_reads_the_same_section d L S Hphysical p hp,
      same_representatives_read_by_the_actual_blowdown d L S Hphysical p hp⟩

end KnotHolonomy.ProofExecution20261113.OriginalGlobalRegularNormalIsUniquelyDeterminedByItsActualPhysicalQuotient
