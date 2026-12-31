import KnotHolonomy.ProofExecution20261113.OriginalInnerPatchedTubeUsesTheSamePolarCoefficients

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalActualOpenEndMetricHasTheExactTubeFormula

-- For an open inclusion both the derivative and its inverse act by
-- the identity in the induced charts, even on the curved sphere.
private theorem inclusionDerivative
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 3) M]
    (U : TopologicalSpace.Opens M) (q : U) :
    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) q =
      ContinuousLinearMap.id ℝ (Model 3) := by
  have hd := (contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := U)).mdifferentiableAt
    (x := q) (by simp)
  rw [hd.mfderiv_abuse]
  have he : writtenInExtChartAt (𝓡 3) (𝓡 3) q (Subtype.val : U → M) =ᶠ[
      𝓝 (extChartAt (𝓡 3) q q)] (id : Model 3 → Model 3) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) q] with x hx
    exact (extChartAt (𝓡 3) q).right_inv hx
  simpa only [ModelWithCorners.range_eq_univ, fderivWithin_univ, fderiv_id]
    using (he.fderiv_eq (𝕜 := ℝ))

-- Choose a global representative of the local spatial map. Outside the
-- open preimage of the complement the chosen value has no geometric use.
set_option maxHeartbeats 900000 in
private theorem spatialLift
    (k : Representative) (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (hY : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x)
    (q : KnotHolonomy.Family.KnotComplement.Complement k)
    (hq : q.val = (Y x).1) :
    let DY := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    ∃ c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement k,
      c x = q ∧ (Subtype.val ∘ c) =ᶠ[𝓝 x] Prod.fst ∘ Y ∧
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x ∧
      ∀ u : Model 4, (mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) : Model 3) =
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement k → UnitS3) q).inverse
          (DY u).1 := by
  classical
  intro DY
  let U := KnotHolonomy.Family.KnotComplement.complementOpen k
  let c : Model 4 → U := fun y =>
    if h : (Y y).1 ∈ U then ⟨(Y y).1, h⟩ else q
  have hx : (Y x).1 ∈ U := hq ▸ q.property
  have hc : c x = q := by
    apply Subtype.ext
    simp only [c, dite_eq_left hx]
    exact hq.symm
  have hπ : MDifferentiableAt Completion.ambientEndModel (𝓡 3)
      (Prod.fst : UnitS3 × Completion.PositiveTime → UnitS3) (Y x) :=
    mdifferentiableAt_fst
  have hs := hπ.comp x hY
  have he : Subtype.val ∘ c =ᶠ[𝓝 x] Prod.fst ∘ Y := by
    filter_upwards [hs.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hx)] with y hy
    change (Y y).1 ∈ U at hy
    change (c y).val = (Y y).1
    simp only [c, dite_eq_left hy]
  have hval : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) (Subtype.val ∘ c) x :=
    hs.congr_of_eventuallyEq he
  have hd : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x :=
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := DifferentiableWithinAtProp 𝓘(ℝ, Model 4) (𝓡 3)) (U := U) c univ x).mp hval
  refine ⟨c, hc, he, hd, ?_⟩
  intro u
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → UnitS3) (c x) :=
    (contMDiff_subtype_val (U := U) (I := 𝓡 3) (n := ∞) (c x)).mdifferentiableAt
      (by simp)
  have hl := mfderiv_comp x hi hd
  have hr := mfderiv_comp x hπ hY
  rw [inclusionDerivative U (c x), he.mfderiv_eq] at hl
  rw [mfderiv_fst] at hr
  have hv := DFunLike.congr_fun hl ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
  have hw := DFunLike.congr_fun hr ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
  have hinv := congrArg (fun L : Model 3 →L[ℝ] Model 3 => L (DY u).1)
    (ContinuousLinearMap.inverse_id (R := ℝ) (M := Model 3))
  rw [inclusionDerivative U q]
  exact (hv.symm.trans hw).trans hinv.symm

-- Recover coordinates on an entire neighborhood of x. This step uses
-- openness of the original tube domain and injectivity on that domain.
set_option maxHeartbeats 900000 in
private theorem inverseCoordinates
    (k : Representative) (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4)
    (c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement k)
    (hc : Subtype.val ∘ c =ᶠ[𝓝 x] Prod.fst ∘ Y)
    (hf : DifferentiableAt ℝ f x)
    (he : Y =ᶠ[𝓝 x] fun y => (tubeMap k ((p y).1, normalProjection (f y)), (p y).2))
    (hr : ‖normalProjection (f x)‖ < tubeRadius k) :
    c x ∈ puncturedTube k ∧
    tubeInverse k ∘ c =ᶠ[𝓝 x] (fun y => ((p y).1, normalProjection (f y))) := by
  let t : Model 4 → Source := fun y => ((p y).1, normalProjection (f y))
  have hs : ContinuousAt (fun y => ‖normalProjection (f y)‖) x :=
    (normalProjection.continuous.continuousAt.comp hf.continuousAt).norm
  have hd : ∀ᶠ y in 𝓝 x, t y ∈ (tubeDomainOpen k : Set Source) :=
    hs.eventually (gt_mem_nhds hr)
  have hv : ∀ᶠ y in 𝓝 x, c y ∈ puncturedTube k ∧ tubeInverse k (c y) = t y := by
    filter_upwards [hc, he, hd] with y hy hy' hyD
    have ht : tubeMap k (t y) = (c y).val :=
      (congrArg Prod.fst hy').symm.trans hy.symm
    have hm : c y ∈ puncturedTube k := ⟨t y, hyD, ht⟩
    exact ⟨hm, tubeMap_injOn k (tubeInverse_mem_domain k hm) hyD
      ((tubeInverse_right_inv k hm).trans ht.symm)⟩
  exact ⟨hv.self_of_nhds.1, hv.mono fun _ h => h.2⟩

-- The time component is the outward time on each of the two ends.
-- Its derivative is read off before the spatial metric is evaluated.
set_option maxHeartbeats 900000 in
private theorem timeComponent
    (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (p : Model 4 → Circle × Completion.PositiveTime)
    (hY : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x)
    (hp : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x)
    (ht : Prod.snd ∘ Y =ᶠ[𝓝 x] Prod.snd ∘ p) :
    let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let DY := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    ∀ u, (DY u).2 = (P u).2 := by
  intro P DY u
  have hl := mfderiv_comp x
    (mdifferentiableAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) hY
  have hr := mfderiv_comp x
    (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ))) hp
  rw [mfderiv_snd, ht.mfderiv_eq] at hl
  rw [mfderiv_snd] at hr
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u
  exact (DFunLike.congr_fun hl w).symm.trans (DFunLike.congr_fun hr w)

set_option maxHeartbeats 900000 in
theorem actualOpenEndTubeFormula :
    ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool) (ν : ℕ)
    (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
    let G := CompletionGeometryAssembly.geometryData d
    let k := ASDGeometry.endKnot (K := K) e
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
    DifferentiableAt ℝ f x →
    Y =ᶠ[𝓝 x] (fun y => (tubeMap k ((p y).1, normalProjection (f y)), (p y).2)) →
    ∀ hp : openEndMap (d := d) e (Y x) ∉ range (Completion.surfaceMap d),
    ‖normalProjection (f x)‖ < tubeRadius k →
    ‖normalProjection (f x)‖ ≤ innerRadius k →
    let L := fderiv ℝ f x
    let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let DY := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    (Y x).2 = (p x).2 ∧
    (Y x).1 = tubeMap k ((p x).1, normalProjection (f x)) ∧
    endBoundaryPoint G e (Y x) hp ∈ puncturedTube k ∧
    tubeInverse k (endBoundaryPoint G e (Y x) hp) = ((p x).1, normalProjection (f x)) ∧
    (∀ u, (DY u).2 = (P u).2) ∧
    ∀ u v, (DY u).2 * (DY v).2 +
      patchedConeInner k (ν : ℝ) (endBoundaryPoint G e (Y x) hp)
        (endSpatialVector G e (Y x) hp (DY u))
        (endSpatialVector G e (Y x) hp (DY v)) =
      ((P u).2 * (P v).2 +
        tubeLongitudinalSpeed k (p x).1 ^ 2 *
          tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
      radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
      normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
        angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v) := by
  intro K d e ν x Y p f G k hY hP hf he hp hr hinner L P DY
  let q := endBoundaryPoint G e (Y x) hp
  have ht : Prod.snd ∘ Y =ᶠ[𝓝 x] Prod.snd ∘ p := by
    filter_upwards [he] with y hy
    exact congrArg Prod.snd hy
  have htime := timeComponent x Y p hY hP ht
  obtain ⟨c, hcx, hc, hdc, hvel⟩ := spatialLift k x Y hY q rfl
  obtain ⟨hm, hi⟩ := inverseCoordinates k x Y p f c hc hf he hr
  have hq : q ∈ puncturedTube k := hcx ▸ hm
  have hinv : tubeInverse k q = ((p x).1, normalProjection (f x)) := by
    rw [← hcx]
    exact hi.eq_of_nhds
  refine ⟨ht.eq_of_nhds, congrArg Prod.fst he.eq_of_nhds, hq, hinv, htime, ?_⟩
  intro u v
  let Dc := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
  let S := fun w => endSpatialVector G e (Y x) hp (DY w)
  have hslot : ∀ w, (Dc w : Model 3) = S w := hvel
  have htransport : ∀ (a b : KnotHolonomy.Family.KnotComplement.Complement k),
      a = b → ∀ (U V : TangentSpace (𝓡 3) a) (U' V' : TangentSpace (𝓡 3) b),
      (U : Model 3) = U' → (V : Model 3) = V' →
      patchedConeInner k (ν : ℝ) a U V = patchedConeInner k (ν : ℝ) b U' V' := by
    intro a b hab
    subst b
    intro U V U' V' hU hV
    exact congrArg₂ (patchedConeInner k (ν : ℝ) a) hU hV
  have hspace : patchedConeInner k (ν : ℝ) q (S u) (S v) =
      patchedConeInner k (ν : ℝ) (c x) (Dc u) (Dc v) :=
    (htransport (c x) q hcx (Dc u) (Dc v) (S u) (S v) (hslot u) (hslot v)).symm
  have hmetric :=
    OriginalInnerPatchedTubeUsesTheSamePolarCoefficients.innerPatchedTubeFormula
      k ν x c p f hdc hP hf hm hinner hi u v
  have htotal := hspace.trans hmetric
  change (DY u).2 * (DY v).2 + patchedConeInner k (ν : ℝ) q (S u) (S v) = _
  rw [htime u, htime v, htotal]
  simp only [add_assoc, P, L]

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool) (ν : ℕ)
    (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
    let G := CompletionGeometryAssembly.geometryData d
    let k := ASDGeometry.endKnot (K := K) e
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
    DifferentiableAt ℝ f x →
    Y =ᶠ[𝓝 x] (fun y => (tubeMap k ((p y).1, normalProjection (f y)), (p y).2)) →
    ∀ hp : openEndMap (d := d) e (Y x) ∉ range (Completion.surfaceMap d),
    ‖normalProjection (f x)‖ < tubeRadius k →
    ‖normalProjection (f x)‖ ≤ innerRadius k →
    let L := fderiv ℝ f x
    let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let DY := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    (Y x).2 = (p x).2 ∧
    (Y x).1 = tubeMap k ((p x).1, normalProjection (f x)) ∧
    endBoundaryPoint G e (Y x) hp ∈ puncturedTube k ∧
    tubeInverse k (endBoundaryPoint G e (Y x) hp) = ((p x).1, normalProjection (f x)) ∧
    (∀ u, (DY u).2 = (P u).2) ∧
    ∀ u v, (DY u).2 * (DY v).2 +
      patchedConeInner k (ν : ℝ) (endBoundaryPoint G e (Y x) hp)
        (endSpatialVector G e (Y x) hp (DY u))
        (endSpatialVector G e (Y x) hp (DY v)) =
      ((P u).2 * (P v).2 +
        tubeLongitudinalSpeed k (p x).1 ^ 2 *
          tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
      radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
      normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
        angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v) := actualOpenEndTubeFormula

end KnotHolonomy.ProofExecution20261113.OriginalActualOpenEndMetricHasTheExactTubeFormula
