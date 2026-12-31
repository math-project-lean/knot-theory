import KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalMetricSeam CompletionNativeEndNormalMetric
open CompletionAttachTopology OriginalSeamParametersCarryTheirOrderedNormalDisk
local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedEndsDetectTheAmbientEndRegion

section Attach
variable {M : Type} (A : Set M)

-- A core representative can represent an end point only by the
-- original seam relation. In particular its time is forced to zero.
private theorem core_meets_end (x : M) (p : A × Completion.EndTime)
    (h : Completion.core A x = Completion.endMap A p) :
    x = p.1.val ∧ p.2 = Completion.endTimeZero := by
  have hr : (Completion.seamSetoid A).r (Sum.inl x) (Sum.inr p) :=
    Quotient.exact h
  rcases (seamSetoid_iff M A _ _).mp hr with he | hs | hs
  · cases he
  · obtain ⟨a,hx,hp⟩ := hs
    have he : p = (a, Completion.endTimeZero) := Sum.inr.inj hp
    subst p
    exact ⟨Sum.inl.inj hx,rfl⟩
  · obtain ⟨a,hp,_⟩ := hs
    cases hp

private theorem core_in_end_iff (x : M) :
    Completion.core A x ∈ range (Completion.endMap A) ↔ x ∈ A := by
  constructor
  · rintro ⟨p,hp⟩
    rw [(core_meets_end A x p hp.symm).1]
    exact p.1.property
  · intro hx
    exact ⟨(⟨x,hx⟩,Completion.endTimeZero),
      (Completion.core_eq_end_zero A ⟨x,hx⟩).symm⟩

variable [TopologicalSpace M] [T2Space M]

private theorem closed_pieces (hA : IsClosed A) :
    IsClosed (range (Completion.endMap A)) ∧
    IsClosed (range (Completion.core A)) := by
  have hq := attach_quotient_closed M A hA
  have he : IsClosed (range (Sum.inr : A × Completion.EndTime →
      Completion.Pieces M A)) := by
    simpa only [Set.image_univ] using
      (isClosedMap_inr _ (isClosed_univ : IsClosed (univ : Set (A × Completion.EndTime))))
  have hc : IsClosed (range (Sum.inl : M → Completion.Pieces M A)) := by
    simpa only [Set.image_univ] using
      (isClosedMap_inl _ (isClosed_univ : IsClosed (univ : Set M)))
  have h₁ := hq _ he
  have h₂ := hq _ hc
  rw [← Set.range_comp] at h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem positive_inside (hA : IsClosed A) (a : A)
    (t : Completion.PositiveTime) :
    Completion.endMap A (a,Completion.positiveTimeToEndTime t) ∈
      interior (range (Completion.endMap A)) := by
  have hsub : (range (Completion.core A))ᶜ ⊆ range (Completion.endMap A) := by
    intro y hy
    obtain ⟨p,rfl⟩ := Quotient.exists_rep y
    cases p with
    | inl x => exact (hy ⟨x,rfl⟩).elim
    | inr p => exact ⟨p,rfl⟩
  apply interior_maximal hsub (closed_pieces A hA).2.isOpen_compl
  rintro ⟨x,hx⟩
  have ht := (core_meets_end A x (a,Completion.positiveTimeToEndTime t) hx).2
  have hz : (t : ℝ) = 0 := congrArg Subtype.val ht
  exact (ne_of_gt (show 0 < (t : ℝ) from t.property)) hz

end Attach

variable {K : Representative} (d : ImmersedDisk K)

private theorem exact_surface_preimage (p : Completion.Surface d) :
    Completion.surfaceMap d p ∈ range (Completion.ambientEnd d) ↔
      p ∈ closedEnds d := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep p
  cases q with
  | inl x =>
    change Completion.core (Completion.AmbientBoundary d) (globalProperTransform d x)
      ∈ range (Completion.endMap (Completion.AmbientBoundary d)) ↔
      Completion.core (Completion.SourceBoundary d) x ∈
        range (Completion.endMap (Completion.SourceBoundary d))
    rw [core_in_end_iff, core_in_end_iff]
    change x ∈ globalProperTransform d ⁻¹' (𝓡∂ 4).boundary (GlobalBlowup d) ↔
      x ∈ (𝓡∂ 2).boundary (PuncturedSource d)
    rw [globalProperTransform_boundary_preimage d]
  | inr p =>
    exact iff_of_true ⟨(Completion.boundarySurfaceMap d p.1,p.2),rfl⟩ ⟨p,rfl⟩

universe u

private def signedSeam {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} (A : Set M)
    (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (p : S × Completion.SeamTime d) : Completion.Attach M A :=
  if h : (p.2 : ℝ) ≤ 0 then
    Completion.core A (C (p.1, Completion.compactSeamTime d p.2 h))
  else Completion.endMap A (b p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)


private def seamEndTime {K : Representative} (d : ImmersedDisk K)
    (t : Completion.EndTime) : Completion.SeamTime d :=
  ⟨(t : ℝ), by
    have hw := (globalCollarWidth_properties d).1
    have ht := t.property
    change 0 ≤ (t : ℝ) at ht
    change -globalCollarWidth d < (t : ℝ)
    linarith⟩


private theorem signedSeam_end {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} (A : Set M)
    (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (hzero : ∀ s, C (s, globalCollarTimeZero d) = (b s).val)
    (p : S × Completion.EndTime) :
    signedSeam d A C b (p.1, seamEndTime d p.2) = Completion.endMap A (b p.1, p.2) := by
  by_cases ht : (p.2 : ℝ) = 0
  · have hz : p.2 = Completion.endTimeZero := Subtype.ext ht
    have hc : Completion.compactSeamTime d (seamEndTime d p.2) (by change (p.2 : ℝ) ≤ 0; rw [ht]) =
        globalCollarTimeZero d := Subtype.ext (by change -(p.2 : ℝ) = 0; rw [ht]; simp)
    have hp : ((seamEndTime d p.2 : Completion.SeamTime d) : ℝ) ≤ 0 := by
      change (p.2 : ℝ) ≤ 0
      rw [ht]
    rw [signedSeam, dite_eq_left hp, hc, hzero, Completion.core_eq_end_zero, hz]
  · have hp : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.property (Ne.symm ht)
    have hn : ¬ ((seamEndTime d p.2 : Completion.SeamTime d) : ℝ) ≤ 0 := by
      change ¬ (p.2 : ℝ) ≤ 0
      exact not_le_of_gt hp
    rw [signedSeam, dite_eq_right hn]
    rfl


private theorem outerSurface_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : Circle) (t : Completion.EndTime) :
    Completion.outerSurfaceSeam d (s, seamEndTime d t) =
      Completion.surfaceEnd d (Completion.outerSourceBoundary d s, t) := by
  change signedSeam d (Completion.SourceBoundary d) (restrictedOuterSourceCollar d)
    (Completion.outerSourceBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.SourceBoundary d) (restrictedOuterSourceCollar d)
    (Completion.outerSourceBoundary d) (restrictedOuterSourceCollar_zero d) (s, t)

private theorem innerSurface_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : Circle) (t : Completion.EndTime) :
    Completion.innerSurfaceSeam d (s, seamEndTime d t) =
      Completion.surfaceEnd d (Completion.innerSourceBoundary d s, t) := by
  change signedSeam d (Completion.SourceBoundary d) (restrictedInnerSourceCollar d)
    (Completion.innerSourceBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.SourceBoundary d) (restrictedInnerSourceCollar d)
    (Completion.innerSourceBoundary d) (restrictedInnerSourceCollar_zero d) (s, t)

private theorem outer_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) (t : Completion.EndTime) :
    Completion.outerSeam d (s, seamEndTime d t) =
      Completion.ambientEnd d (Completion.outerBoundary d s, t) := by
  change signedSeam d (Completion.AmbientBoundary d) (globalOuterCollar d)
    (Completion.outerBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.AmbientBoundary d) (globalOuterCollar d)
    (Completion.outerBoundary d) (fun _ => rfl) (s, t)

private theorem inner_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) (t : Completion.EndTime) :
    Completion.innerSeam d (s, seamEndTime d t) =
      Completion.ambientEnd d (Completion.innerBoundary d s, t) := by
  change signedSeam d (Completion.AmbientBoundary d) (globalInnerCollar d)
    (Completion.innerBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.AmbientBoundary d) (globalInnerCollar d)
    (Completion.innerBoundary d) (fun _ => rfl) (s, t)


private theorem end_disk_inside (e : Bool) (p : Circle × Completion.PositiveTime)
    (v : Model 2) :
    endDiskMap d e p v ∈ interior (range (Completion.ambientEnd d)) := by
  have hA : IsClosed (Completion.AmbientBoundary d) :=
    (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  let s := tubeMap (ASDGeometry.endKnot (K := K) e) (p.1,v)
  cases e
  · exact positive_inside (Completion.AmbientBoundary d) hA
      (Completion.innerBoundary d s) p.2
  · exact positive_inside (Completion.AmbientBoundary d) hA
      (Completion.outerBoundary d s) p.2

-- Read the same entire disk in the ordered coordinates of the original
-- seam, without choosing new coordinates after entering the open end.
private theorem read_ordered_disk (e : Bool) (p : Circle × Completion.PositiveTime) :
    ∃ (L : PartialDiffeomorph 𝓘(ℝ, Model 4) IT
          (Model 4) (Source × Completion.SeamTime d) ∞) (x : Model 2),
      ∀ v : Model 2,
        let z : Model 4 := WithLp.toLp 2 ![x 0,x 1,v 0,v 1]
        z ∈ L.source ∧ L z = ((p.1,v),positiveToSeam d p.2) ∧
        seamDiskMap d e ((L z).1.1,(L z).2) (L z).1.2 = endDiskMap d e p v := by
  obtain ⟨h,L,x,_,hx,ht,_,_,_,_,_,_,_,_,hread⟩ :=
    the_seam_parameters_carry_their_ordered_normal_disk d e
      (p.1,positiveToSeam d p.2)
  refine ⟨L,x,?_⟩
  intro v
  let z : Model 4 := WithLp.toLp 2 ![x 0,x 1,v 0,v 1]
  have hz := hread x hx v
  have hl : L z = ((p.1,v),positiveToSeam d p.2) := by
    exact hz.2.2.1.trans (by rw [ht])
  refine ⟨hz.2.1,hl,?_⟩
  change seamDiskMap d e ((L z).1.1,(L z).2) (L z).1.2 = _
  rw [hl]
  exact congrFun (seamDiskMap_positive d e p) v

theorem closed_ends_detect_the_ambient_end_region :
∀ {K : Representative} (d : ImmersedDisk K),
    let H := range (Completion.ambientEnd d)
    IsClosed H ∧
    (∀ p, Completion.surfaceMap d p ∈ H ↔ p ∈ closedEnds d) ∧
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime),
      seamSurface d e (p.1,positiveToSeam d p.2) = endSurface d e p ∧
      seamSurface d e (p.1,positiveToSeam d p.2) ∈ closedEnds d ∧
      seamDiskMap d e (p.1,positiveToSeam d p.2) = endDiskMap d e p ∧
      ∀ v : Model 2, endDiskMap d e p v ∈ interior H ∧
        seamDiskMap d e (p.1,positiveToSeam d p.2) v ∈ interior H ∧
        seamDiskMap d e (p.1,positiveToSeam d p.2) v ∈ H) ∧
    (∀ (e : Bool) (s : Circle) (t : Completion.EndTime)
        (τ : Completion.SeamTime d), (τ : ℝ) = (t : ℝ) →
      seamSurface d e (s,τ) =
        Completion.surfaceEnd d
          ((if e then Completion.outerSourceBoundary d else Completion.innerSourceBoundary d) s,t) ∧
      seamSurface d e (s,τ) ∈ closedEnds d ∧
      ∀ v : Model 2,
        let q := tubeMap (ASDGeometry.endKnot (K := K) e) (s,v)
        seamDiskMap d e (s,τ) v = Completion.ambientEnd d
          ((if e then Completion.outerBoundary d else Completion.innerBoundary d) q,t) ∧
        seamDiskMap d e (s,τ) v ∈ H) ∧
    ∀ (e : Bool) (p : Circle × Completion.PositiveTime),
      ∃ (L : PartialDiffeomorph 𝓘(ℝ, Model 4) IT
          (Model 4) (Source × Completion.SeamTime d) ∞) (x : Model 2),
        ∀ v : Model 2,
          let z : Model 4 := WithLp.toLp 2 ![x 0,x 1,v 0,v 1]
          z ∈ L.source ∧ L z = ((p.1,v),positiveToSeam d p.2) ∧
          seamDiskMap d e ((L z).1.1,(L z).2) (L z).1.2 = endDiskMap d e p v := by
  intro K d H
  have hA : IsClosed (Completion.AmbientBoundary d) :=
    (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  refine ⟨(closed_pieces (Completion.AmbientBoundary d) hA).1,
    exact_surface_preimage d,?_,?_,read_ordered_disk d⟩
  · intro e p
    refine ⟨seamSurface_positive d e p,?_,seamDiskMap_positive d e p,?_⟩
    · rw [seamSurface_positive]
      cases e
      · exact ⟨(Completion.innerSourceBoundary d p.1,Completion.positiveTimeToEndTime p.2),rfl⟩
      · exact ⟨(Completion.outerSourceBoundary d p.1,Completion.positiveTimeToEndTime p.2),rfl⟩
    · intro v
      rw [seamDiskMap_positive]
      have hi := end_disk_inside d e p v
      exact ⟨hi,hi,interior_subset hi⟩
  · intro e s t τ hτ
    have he : τ = seamEndTime d t := Subtype.ext hτ
    subst τ
    have hs : seamSurface d e (s,seamEndTime d t) =
        Completion.surfaceEnd d
          ((if e then Completion.outerSourceBoundary d else Completion.innerSourceBoundary d) s,t) := by
      cases e
      · exact innerSurface_seam_end d s t
      · exact outerSurface_seam_end d s t
    refine ⟨hs,⟨_,hs.symm⟩,?_⟩
    intro v q
    have hd : seamDiskMap d e (s,seamEndTime d t) v = Completion.ambientEnd d
        ((if e then Completion.outerBoundary d else Completion.innerBoundary d) q,t) := by
      cases e
      · exact inner_seam_end d q t
      · exact outer_seam_end d q t
    exact ⟨hd,⟨_,hd.symm⟩⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let H := range (Completion.ambientEnd d)
    IsClosed H ∧
    (∀ p, Completion.surfaceMap d p ∈ H ↔ p ∈ closedEnds d) ∧
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime),
      seamSurface d e (p.1,positiveToSeam d p.2) = endSurface d e p ∧
      seamSurface d e (p.1,positiveToSeam d p.2) ∈ closedEnds d ∧
      seamDiskMap d e (p.1,positiveToSeam d p.2) = endDiskMap d e p ∧
      ∀ v : Model 2, endDiskMap d e p v ∈ interior H ∧
        seamDiskMap d e (p.1,positiveToSeam d p.2) v ∈ interior H ∧
        seamDiskMap d e (p.1,positiveToSeam d p.2) v ∈ H) ∧
    (∀ (e : Bool) (s : Circle) (t : Completion.EndTime)
        (τ : Completion.SeamTime d), (τ : ℝ) = (t : ℝ) →
      seamSurface d e (s,τ) =
        Completion.surfaceEnd d
          ((if e then Completion.outerSourceBoundary d else Completion.innerSourceBoundary d) s,t) ∧
      seamSurface d e (s,τ) ∈ closedEnds d ∧
      ∀ v : Model 2,
        let q := tubeMap (ASDGeometry.endKnot (K := K) e) (s,v)
        seamDiskMap d e (s,τ) v = Completion.ambientEnd d
          ((if e then Completion.outerBoundary d else Completion.innerBoundary d) q,t) ∧
        seamDiskMap d e (s,τ) v ∈ H) ∧
    ∀ (e : Bool) (p : Circle × Completion.PositiveTime),
      ∃ (L : PartialDiffeomorph 𝓘(ℝ, Model 4) IT
          (Model 4) (Source × Completion.SeamTime d) ∞) (x : Model 2),
        ∀ v : Model 2,
          let z : Model 4 := WithLp.toLp 2 ![x 0,x 1,v 0,v 1]
          z ∈ L.source ∧ L z = ((p.1,v),positiveToSeam d p.2) ∧
          seamDiskMap d e ((L z).1.1,(L z).2) (L z).1.2 = endDiskMap d e p v := closed_ends_detect_the_ambient_end_region

end KnotHolonomy.ProofExecution20261113.OriginalClosedEndsDetectTheAmbientEndRegion
