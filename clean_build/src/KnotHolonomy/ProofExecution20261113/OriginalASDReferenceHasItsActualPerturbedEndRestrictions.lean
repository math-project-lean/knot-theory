import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
universe u

open KnotHolonomy.Dots.Development
open KnotHolonomy.Family.KnotComplement

open private smoothOriginalSection_surjective_at
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

private theorem boundary_inclusion_derivative_is_invertible {K : Representative}
    (x : Complement K) :
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → UnitS3) x).IsInvertible := by
  let inc : Complement K → UnitS3 := Subtype.val
  have hImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 3) (𝓡 3) ∞ inc x :=
    IsImmersionAtOfComplement.of_opens (complementOpen K) x
  let L : Model 3 →L[ℝ] Model 3 := mfderiv (𝓡 3) (𝓡 3) inc x
  have hInj : Function.Injective L.toLinearMap := hImm.mfderiv_injective (by simp)
  have hSurj := LinearMap.injective_iff_surjective.mp hInj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv, rfl⟩

/-- Each coefficient in the displayed end frame is the value of a globally smooth test section. -/
private theorem smooth_end_section_has_each_value {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (a : SU2Model) :
    ∃ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s ∧
      ASDReference.endSection E side s p = a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  let q := ASDGeometry.endPoint G side p hp
  have hValue : ∃ z : E.Fiber q, ASDReference.endCoefficient E side q z = a := by
    cases side with
    | false =>
      have hBase : q.val ∈ E.inner.baseSet :=
        E.inner_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
      let e := E.inner.continuousLinearEquivAt ℂ q.val hBase
      exact ⟨e.symm a, e.apply_symm_apply a⟩
    | true =>
      have hBase : q.val ∈ E.outer.baseSet :=
        E.outer_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
      let e := E.outer.continuousLinearEquivAt ℂ q.val hBase
      exact ⟨e.symm a, e.apply_symm_apply a⟩
  obtain ⟨z, hz⟩ := hValue
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q z
  refine ⟨s, hs, ?_⟩
  rw [ASDReference.endSection, dite_eq_left hp]
  change ASDReference.endCoefficient E side q (s q) = a
  rw [hsq, hz]

private theorem restriction_connection_unique {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega)
    (side : Bool) (r : Completion.PositiveTime)
    (A : S.bundle.NativeConnection)
    (B₁ B₂ : FloerPerturbations.SmoothConnection (ASDGeometry.endKnot (K := K) side))
    (h₁ : CobordismPerturbations.EndRestrictionRelation S A side r B₁)
    (h₂ : CobordismPerturbations.EndRestrictionRelation S A side r B₂) : B₁ = B₂ := by
  classical
  let G := S.completion
  apply Subtype.ext
  funext x
  apply ContinuousLinearMap.ext
  intro u
  funext i j
  let p : UnitS3 × Completion.PositiveTime := (x.val, r)
  have hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
    have hx := x.property
    cases side with
    | false =>
      change p ∉ Completion.innerOpenEnd d ⁻¹' range (Completion.surfaceMap d)
      rw [G.innerOpenEnd_surface_preimage]
      exact hx
    | true =>
      change p ∉ Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d)
      rw [G.outerOpenEnd_surface_preimage]
      exact hx
  have hx : ASDGeometry.endBoundaryPoint G side p hp = x := Subtype.ext rfl
  let inc : Complement (ASDGeometry.endKnot (K := K) side) → UnitS3 := Subtype.val
  let v : TangentSpace Completion.ambientEndModel p := (mfderiv (𝓡 3) (𝓡 3) inc x u, 0)
  have hSpatial : ASDGeometry.endSpatialVector G side p hp v = u := by
    change (mfderiv (𝓡 3) (𝓡 3) inc (ASDGeometry.endBoundaryPoint G side p hp)).inverse
      (mfderiv (𝓡 3) (𝓡 3) inc x u) = u
    rw [hx]
    exact (boundary_inclusion_derivative_is_invertible x).inverse_apply_self u
  let col : SU2Model := WithLp.toLp 2 (fun k : Fin 2 => if k = j then (1 : ℂ) else 0)
  obtain ⟨s, hs, hCol⟩ := smooth_end_section_has_each_value S.bundle side p hp col
  have heq := add_left_cancel ((h₁ s hs p rfl hp v rfl).symm.trans (h₂ s hs p rfl hp v rfl))
  have hEntry := congrArg (fun z : SU2Model => z i) heq
  change (∑ k : Fin 2, B₁.val (ASDGeometry.endBoundaryPoint G side p hp)
      (ASDGeometry.endSpatialVector G side p hp v) i k * ASDReference.endSection S.bundle side s p k) =
    (∑ k : Fin 2, B₂.val (ASDGeometry.endBoundaryPoint G side p hp)
      (ASDGeometry.endSpatialVector G side p hp v) i k * ASDReference.endSection S.bundle side s p k) at hEntry
  rw [hSpatial, hx, hCol] at hEntry
  simpa [col, mul_ite] using hEntry

theorem the_original_reference_has_its_actual_perturbed_end_restrictions :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions →
    ∃ R : CobordismPerturbations.EndRestrictionOutput S S.reference.val.val,
      ∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R.connection side r hr = S.boundary side := by
  intro K d ν omega S hGeometry
  have hRestriction (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val) :
      CobordismPerturbations.EndRestrictionRelation S S.reference.val.val side r (S.boundary side) := by
    intro s hs p hTime hp v _hSpatial
    exact hGeometry.ends side s hs p (by rw [hTime]; exact hr) hp v
  let R : CobordismPerturbations.EndRestrictionOutput S S.reference.val.val :=
    { connection := fun side _ _ => S.boundary side
      equation := hRestriction
      unique := fun side r hr B hB =>
        restriction_connection_unique S side r S.reference.val.val B (S.boundary side)
          hB (hRestriction side r hr) }
  exact ⟨R, fun _ _ _ => rfl⟩

#print axioms the_original_reference_has_its_actual_perturbed_end_restrictions
end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
