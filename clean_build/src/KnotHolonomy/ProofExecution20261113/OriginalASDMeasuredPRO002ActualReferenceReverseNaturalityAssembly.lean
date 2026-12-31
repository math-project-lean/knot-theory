import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFiniteDeckIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002UniformFullAxisCores
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure

open scoped Matrix Matrix.Norms.Elementwise

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualFreeOrbitTensorGerms.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFreeOrbitTensorGerms
abbrev V := EuclideanSpace ℝ (Fin 4)

private def deckSmoothAction
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]
    (D : G →* (V ≃ₗᵢ[ℝ] V)) (R : G →* (F ≃ₗᵢ[ℝ] F))
    (g : G) (f : V → F) : V → F := fun x => R g (f ((D g).symm x))

private theorem deckSmoothAction_smooth
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]
    (D : G →* (V ≃ₗᵢ[ℝ] V)) (R : G →* (F ≃ₗᵢ[ℝ] F))
    (g : G) (f : V → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deckSmoothAction D R g f) :=
  (R g).toContinuousLinearEquiv.contDiff.comp
    (hf.comp (D g).symm.toContinuousLinearEquiv.contDiff)

private theorem deckSmoothAction_mul
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]
    (D : G →* (V ≃ₗᵢ[ℝ] V)) (R : G →* (F ≃ₗᵢ[ℝ] F))
    (g h : G) (f : V → F) :
    deckSmoothAction D R g (deckSmoothAction D R h f) = deckSmoothAction D R (g*h) f := by
  funext x
  simp only [deckSmoothAction,map_mul]
  rfl

/-- Every smooth vector valued germ at a free point of the same finite source
action has a compact equivariant extension. The target action is arbitrary;
in particular this applies to the full tensor coordinate representation,
without identifying rank one with a scalar representation. -/
theorem same_finite_free_orbit_has_a_compact_equivariant_smooth_germ
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [Fintype G]
    (D : G →* (V ≃ₗᵢ[ℝ] V)) (R : G →* (F ≃ₗᵢ[ℝ] F))
    (U : Set V) (hU : IsOpen U) (hMaps : ∀ g : G, MapsTo (D g : V → V) U U)
    (x : V) (hx : x ∈ U) (hFree : ∀ g : G, D g x = x → g = 1)
    (f : V → F) (hf : ContDiff ℝ ∞ f) :
    ∃ theta : V → F,
      ContDiff ℝ ∞ theta ∧ HasCompactSupport theta ∧ tsupport theta ⊆ U ∧
      (∀ (g : G) (z : V), theta (D g z) = R g (theta z)) ∧
      theta =ᶠ[𝓝 x] f := by
  classical
  let bad : Set V := (fun g : G => (D g).symm x) '' {g | g ≠ 1}
  have hBadFinite : bad.Finite := (Set.toFinite {g : G | g ≠ 1}).image _
  have hxBad : x ∉ bad := by
    rintro ⟨g,hg,hgx⟩
    have hFix : D g x = x := by
      have h := congrArg (D g) hgx
      simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm
    exact hg (hFree g hFix)
  have hOpen : IsOpen (U \ bad) := hU.inter hBadFinite.isClosed.isOpen_compl
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds ⟨hx,hxBad⟩)
  let bump : ContDiffBump x :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hBumpSupport : tsupport (bump : V → ℝ) ⊆ U \ bad := by
    rw [bump.tsupport_eq]
    intro z hz
    apply hBall
    exact lt_of_le_of_lt hz (by change r / 2 < r; linarith)
  let cut : V → F := fun z => bump z • f z
  have hCut : ContDiff ℝ ∞ cut := bump.contDiff.smul hf
  have hCutSupport : tsupport cut ⊆ tsupport (bump : V → ℝ) :=
    tsupport_smul_subset_left (bump : V → ℝ) f
  have hCutCompact : HasCompactSupport cut :=
    bump.hasCompactSupport.of_isClosed_subset (isClosed_tsupport cut) hCutSupport
  have hCutU : tsupport cut ⊆ U := fun z hz => (hBumpSupport (hCutSupport hz)).1
  have hCutBad : Disjoint (tsupport cut) bad := by
    apply Set.disjoint_left.mpr
    intro z hz hb
    exact (hBumpSupport (hCutSupport hz)).2 hb
  let Q : Set V := ⋃ g : G, (D g : V → V) '' tsupport cut
  have hQCompact : IsCompact Q := isCompact_iUnion (fun g => hCutCompact.image (D g).continuous)
  have hQU : Q ⊆ U := by
    intro z hz
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := hg
    exact hMaps g (hCutU hy)
  have hQInv (g : G) : MapsTo (D g : V → V) Q Q := by
    intro z hz
    obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := hh
    apply Set.mem_iUnion.mpr
    refine ⟨g*h,y,hy,?_⟩
    simp only [map_mul]
    rfl
  have hCutQ : tsupport cut ⊆ Q := by
    intro z hz
    apply Set.mem_iUnion.mpr
    refine ⟨1,z,hz,?_⟩
    simp
  let theta : V → F := fun z => ∑ g : G, deckSmoothAction D R g cut z
  have hTheta : ContDiff ℝ ∞ theta :=
    ContDiff.sum (fun g _ => deckSmoothAction_smooth D R g cut hCut)
  have hThetaQ : tsupport theta ⊆ Q := by
    apply closure_minimal _ hQCompact.isClosed
    intro z hz
    by_contra hzQ
    apply hz
    have hZero (g : G) : deckSmoothAction D R g cut z = 0 := by
      have hPre : (D g).symm z ∉ tsupport cut := by
        intro h
        apply hzQ
        have hIn := hQInv g (hCutQ h)
        simpa only [LinearIsometryEquiv.apply_symm_apply] using hIn
      simp only [deckSmoothAction,image_eq_zero_of_notMem_tsupport hPre,map_zero]
    simp only [theta,hZero,Finset.sum_const_zero]
  have hEq (g : G) (z : V) : theta (D g z) = R g (theta z) := by
    have hFixed (y : V) : deckSmoothAction D R g theta y = theta y := by
      change R g (∑ h : G, deckSmoothAction D R h cut ((D g).symm y)) = _
      rw [map_sum]
      change (∑ h : G, deckSmoothAction D R g (deckSmoothAction D R h cut) y) = _
      simp only [deckSmoothAction_mul]
      exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => deckSmoothAction D R h cut y)
    have h := hFixed (D g z)
    change R g (theta ((D g).symm (D g z))) = _ at h
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h.symm
  have hIdentity : deckSmoothAction D R 1 cut =ᶠ[𝓝 x] f := by
    filter_upwards [bump.eventuallyEq_one] with z hz
    change bump z = 1 at hz
    simp only [deckSmoothAction,map_one]
    change bump z • f z = f z
    rw [hz,one_smul]
  have hOther (g : G) (hg : g ≠ 1) :
      deckSmoothAction D R g cut =ᶠ[𝓝 x] 0 := by
    have hBad : (D g).symm x ∈ bad := ⟨g,hg,rfl⟩
    have hNot : (D g).symm x ∉ tsupport cut := fun h =>
      Set.disjoint_left.mp hCutBad h hBad
    have hZero : cut =ᶠ[𝓝 ((D g).symm x)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hNot
    have hPull := hZero.comp_tendsto (D g).symm.continuous.continuousAt
    filter_upwards [hPull] with z hz
    change cut ((D g).symm z) = 0 at hz
    simp only [deckSmoothAction,hz,map_zero,Pi.zero_apply]
  have hAll : ∀ᶠ z in 𝓝 x, ∀ g : G,
      deckSmoothAction D R g cut z = if g = 1 then f z else 0 := by
    apply (eventually_all).mpr
    intro g
    by_cases hg : g = 1
    · subst g
      filter_upwards [hIdentity] with z hz
      simpa using hz
    · filter_upwards [hOther g hg] with z hz
      simpa only [if_neg hg,Pi.zero_apply] using hz
  refine ⟨theta,hTheta,hQCompact.of_isClosed_subset (isClosed_tsupport theta) hThetaQ,
    hThetaQ.trans hQU,hEq,?_⟩
  filter_upwards [hAll] with z hz
  simp only [theta,hz]
  simp

/-- Locality and the literal covariance on compact original equivariant
cores determine the covariance on every smooth cover test at a free orbit.
This is the germ step needed before averaging the actual differential row. -/
theorem same_local_operator_has_its_deck_naturality_from_compact_equivariant_germs
    {F H G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Group G] [Fintype G]
    (D : G →* (V ≃ₗᵢ[ℝ] V)) (RF : G →* (F ≃ₗᵢ[ℝ] F))
    (RH : G →* (H ≃ₗᵢ[ℝ] H))
    (U : Set V) (hU : IsOpen U) (hMaps : ∀ g : G, MapsTo (D g : V → V) U U)
    (hFree : ∀ x ∈ U, ∀ g : G, D g x = x → g = 1)
    (P : (V → F) → V → H)
    (hGerm : ∀ (f g : V → F) (x : V), x ∈ U → f =ᶠ[𝓝 x] g → P f x = P g x)
    (hCore : ∀ (theta : V → F), ContDiff ℝ ∞ theta → HasCompactSupport theta →
      tsupport theta ⊆ U → (∀ (g : G) (z : V), theta (D g z) = RF g (theta z)) →
      ∀ (g : G) (x : V), x ∈ U → P theta (D g x) = RH g (P theta x)) :
    ∀ (f : V → F), ContDiff ℝ ∞ f → ∀ (g : G) (x : V), x ∈ U →
      P (fun z => RF g (f ((D g).symm z))) x = RH g (P f ((D g).symm x)) := by
  classical
  intro f hf g x hx
  have hPre : (D g).symm x ∈ U := by
    have h := hMaps g⁻¹ hx
    simpa only [map_inv,LinearIsometryEquiv.inv_def] using h
  obtain ⟨theta,hTheta,hCompact,hSupport,hEquiv,hSame⟩ :=
    same_finite_free_orbit_has_a_compact_equivariant_smooth_germ
      D RF U hU hMaps ((D g).symm x) hPre (hFree _ hPre) f hf
  have hShift : theta =ᶠ[𝓝 x] deckSmoothAction D RF g f := by
    have hPull := hSame.comp_tendsto (D g).symm.continuous.continuousAt
    filter_upwards [hPull] with z hz
    change theta ((D g).symm z) = f ((D g).symm z) at hz
    have he := hEquiv g ((D g).symm z)
    rw [LinearIsometryEquiv.apply_symm_apply] at he
    change theta z = RF g (f ((D g).symm z))
    rw [he,hz]
  have hNatural := hCore theta hTheta hCompact hSupport hEquiv g ((D g).symm x) hPre
  rw [LinearIsometryEquiv.apply_symm_apply] at hNatural
  exact (hGerm theta (deckSmoothAction D RF g f) x hx hShift).symm.trans
    (hNatural.trans (congrArg (RH g) (hGerm theta f ((D g).symm x) hPre hSame)))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFreeOrbitTensorGerms

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualFreeOrbitTensorGerms.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002ActualNormalizedCoverFirstTensor
open OriginalASDMeasuredPRO002ActualFreeOrbitTensorGerms
open OriginalASDMeasuredPRO002ActualFiniteDeckIdentity
open OriginalASDMeasuredPRO002UniformFullAxisCores
open OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
universe u

local instance (p : ℕ) : NormedAddCommGroup (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/- The exact shared GivenNormalizedNativeTensorRows declaration is imported
from ActualNormalizedCoverFirstTensor under this same namespace. -/

/-- The original normalized B and f supplied by the caller give the actual
finite-deck law. Neither B nor f is selected again in this theorem. The proof
uses those very native rows on actual measured compact equivariant cores. -/
theorem same_given_normalized_native_rows_are_deck_natural
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let V := Model 4
        let U := ASDGeometry.uniformizingSource S.completion nu C.chart
        let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
        let Fc1 := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
        let Fc2 := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel
        let A1 := EuclideanSpace ℝ
          (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1)
        let A2 := EuclideanSpace ℝ
          (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
        ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
          (f : V → ℝ), GivenNormalizedNativeTensorRows S hGeom s B f →
          ∀ (G : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype G],
            (∀ g : G, ∃ j : ℤ,
              (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
              (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) →
            (∀ j : ℤ, ∃ g : G,
              (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
              (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) →
            ∀ (coord1 : Fc1 ≃L[ℝ] A1) (coord2 : Fc2 ≃L[ℝ] A2)
              (R1 : G →* (A1 ≃ₗᵢ[ℝ] A1)) (R2 : G →* (A2 ≃ₗᵢ[ℝ] A2)),
              (∀ (g : G) (T : Fc1), R1 g (coord1 T) = coord1
                (g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                  (T.compContinuousLinearMap (fun _ =>
                    g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
              (∀ (g : G) (T : Fc2), R2 g (coord2 T) = coord2
                (g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                  (T.compContinuousLinearMap (fun _ =>
                    g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
              let P := fun (c : V → A1) (z : V) => coord2
                (actualOriginalCoverFirstJetTensor S hGeom s 1 B
                    (fun y => coord1.symm (c y)) z +
                  (f z)⁻¹ • actualCoverFirstJetScalarSymbol 1
                    (fderiv ℝ f z) (coord1.symm (c z)))
              ∀ (c : V → A1), ContDiff ℝ ∞ c → ∀ (g : G) (x : Z),
                P (fun z => R1 g (c (g.val.1.symm z))) x.val =
                  R2 g (P c (g.val.1.symm x.val)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s C V U Z Fc1 Fc2 A1 A2 B f hNativeRows
    G _ hOriginal hIntegers coord1 coord2 R1 R2 hAction1 hAction2 P
  let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
    (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp G.subtype
  have hMaps (g : G) : MapsTo (D g : V → V) Z Z := by
    obtain ⟨j,hD,_⟩ := hOriginal g
    intro z hz
    change g.val.1 z ∈ Z
    rw [hD z]
    refine ⟨C.deck_source j z hz.1,?_⟩
    rw [C.deck_base j z hz.1]
    exact hz.2
  obtain ⟨_,_,_,G0,hFinite0,hOriginal0,hIntegers0,_hCenter0,hFree0,_hBalls0⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  have hOriginal0' : ∀ h : G0,∃ j : ℤ,
      (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
      (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a) := by
    intro h
    obtain ⟨j,hD,hR⟩ := hOriginal0 h
    exact ⟨j,hD,fun a => hR a⟩
  have hIntegers0' : ∀ j : ℤ,∃ h : G0,
      (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
      (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a) := by
    intro j
    obtain ⟨h,hD,hR⟩ := hIntegers0 j
    exact ⟨h,hD,fun a => hR a⟩
  have hSame : G = G0 :=
    same_literal_source_and_fiber_deck_images_are_the_identical_subgroup
      (ASDAdjoint.deckCoordinates nu) (fun j a => C.isotropy j a)
        G G0 hOriginal hIntegers hOriginal0' hIntegers0'
  have hFree : ∀ x ∈ Z, ∀ g : G, D g x = x → g = 1 :=
    same_literal_subgroup_retains_the_actual_free_source_action G G0 hSame Z
      (fun x hx g hFix => hFree0 ⟨x,hx⟩ g hFix)
  let op : (V → Fc1) → V → Fc2 := fun theta z =>
    actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z +
      (f z)⁻¹ • actualCoverFirstJetScalarSymbol 1 (fderiv ℝ f z) (theta z)
  have hOpGerm (theta eta : V → Fc1) (x : V) (h : theta =ᶠ[𝓝 x] eta) :
      op theta x = op eta x := by
    have hValue : theta x = eta x := h.eq_of_nhds
    have hDerivative : fderiv ℝ theta x = fderiv ℝ eta x := h.fderiv_eq
    dsimp only [op]
    have hFirst : actualOriginalCoverFirstJetTensor S hGeom s 1 B theta x =
        actualOriginalCoverFirstJetTensor S hGeom s 1 B eta x := by
      unfold actualOriginalCoverFirstJetTensor
      rw [hDerivative,hValue]
    rw [hFirst,hValue]
  have hGerm (c d : V → A1) (x : V) (_hx : x ∈ Z) (h : c =ᶠ[𝓝 x] d) :
      P c x = P d x := by
    apply congrArg coord2
    apply hOpGerm
    filter_upwards [h] with y hy
    rw [hy]
  obtain ⟨_coord,_hCoord,hUniform⟩ :=
    actual_source_frames_supply_uniform_native_full_axis_core_bounds S hFrame hGeom s 1
  have hCore (c : V → A1) (hc : ContDiff ℝ ∞ c) (hCompact : HasCompactSupport c)
      (hSupport : tsupport c ⊆ Z)
      (hEquiv : ∀ (g : G) (z : V), c (D g z) = R1 g (c z)) :
      ∀ (g : G) (x : V), x ∈ Z → P c (D g x) = R2 g (P c x) := by
    let theta : V → Fc1 := fun z => coord1.symm (c z)
    let Q := tsupport c
    have hTheta : ContDiff ℝ ∞ theta := coord1.symm.contDiff.comp hc
    have hThetaSupport : tsupport theta ⊆ Q := tsupport_comp_subset (map_zero coord1.symm) c
    have hQU : Q ⊆ U := fun z hz => (hSupport hz).1
    have hInv (j : ℤ) (z : V) (hz : z ∈ Q) : ASDAdjoint.deckCoordinates nu j z ∈ Q := by
      obtain ⟨g,hD,_⟩ := hIntegers j
      have hs : MapsTo (D g : V → V) (Function.support c) (Function.support c) := by
        intro y hy
        change c (D g y) ≠ 0
        rw [hEquiv g y]
        exact fun h => hy ((R1 g).injective (h.trans (map_zero (R1 g)).symm))
      rw [←hD z]
      exact hs.closure (D g).continuous hz
    have hThetaDeck (j : ℤ) (z : V) (v : Fin 1 → V) :
        theta (ASDAdjoint.deckCoordinates nu j z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v i)) =
          C.isotropy j (theta z v) := by
      obtain ⟨g,hD,hR⟩ := hIntegers j
      have hDerivative := same_literal_linear_deck_function_has_its_actual_source_derivative
        g.val.1 (ASDAdjoint.deckCoordinates nu j) hD
      have hCov := same_inverse_tensor_coordinates_restore_literal_covariant_equivariance
        coord1 (LinearIsometryEquiv.refl ℝ A1) g.val.1 g.val.2 (R1 g)
        (hAction1 g) c (hEquiv g) z v
      change theta (g.val.1 z) (fun i => g.val.1 (v i)) = g.val.2 (theta z v) at hCov
      have hVectors : (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v i)) =
          (fun i => g.val.1 (v i)) := funext (fun i => hDerivative z (v i))
      rw [hVectors]
      simpa only [hD,hR] using hCov
    have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
    obtain ⟨_N,_hN,_hNtop,hCores⟩ := hUniform 1 Q hCompact hQU hSat
    obtain ⟨b,_hSame,hRead,_hZero,_hBound⟩ := hCores theta hTheta hThetaSupport hThetaDeck
    obtain ⟨Tn,_hTn,hTnOrb,_hValue,hRow⟩ :=
      hNativeRows b.val.val b.val.property.1 b.property
    let thetaB := originalOrbifoldTensorLift S.bundle C 1 b.val.val (b.property s)
    let thetaN := originalOrbifoldTensorLift S.bundle C 2 Tn (hTnOrb s)
    have hNear (z : Z) : thetaB =ᶠ[𝓝 z.val] theta := by
      filter_upwards [C.offAxis_open.mem_nhds z.property] with y hy
      apply ContinuousMultilinearMap.ext
      intro v
      exact (original_orbifold_tensor_lift_value S.bundle C 1 b.val.val
        (b.property s) ⟨y,hy⟩ v).trans (hRead ⟨y,hy⟩ v)
    have hCoreValue (z : Z) : P c z.val = coord2 (thetaN z.val) := by
      have hTensor : thetaN z.val = op thetaB z.val := by
        apply ContinuousMultilinearMap.ext
        intro v
        exact hRow z v
      change coord2 (op theta z.val) = coord2 (thetaN z.val)
      rw [hOpGerm theta thetaB z.val (hNear z).symm,hTensor]
    intro g x hx
    obtain ⟨j,hD,hR⟩ := hOriginal g
    have hDeckFun : ASDAdjoint.deckCoordinates nu j =
        (g.val.1.toContinuousLinearEquiv.toContinuousLinearMap : V → V) :=
      funext (fun z => (hD z).symm)
    have hCov : thetaN (D g x) =
        g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          ((thetaN x).compContinuousLinearMap (fun _ =>
            g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
      apply ContinuousMultilinearMap.ext
      intro v
      have h := original_orbifold_tensor_lift_deck S.bundle C 2 Tn (hTnOrb s)
        j x hx.1 (fun i => g.val.1.symm (v i))
      rw [hDeckFun,g.val.1.toContinuousLinearEquiv.toContinuousLinearMap.fderiv] at h
      change thetaN (g.val.1 x) (fun i => g.val.1 (g.val.1.symm (v i))) =
        C.isotropy j (thetaN x (fun i => g.val.1.symm (v i))) at h
      change thetaN (g.val.1 x) v =
        g.val.2 (thetaN x (fun i => g.val.1.symm (v i)))
      simpa only [LinearIsometryEquiv.apply_symm_apply,hR] using h
    calc
      P c (D g x) = coord2 (thetaN (D g x)) := hCoreValue ⟨_,hMaps g hx⟩
      _ = R2 g (coord2 (thetaN x)) := (congrArg coord2 hCov).trans (hAction2 g (thetaN x)).symm
      _ = R2 g (P c x) := congrArg (R2 g) (hCoreValue ⟨x,hx⟩).symm
  intro c hc g x
  exact same_local_operator_has_its_deck_naturality_from_compact_equivariant_germs
    D R1 R2 Z C.offAxis_open hMaps hFree P hGerm hCore c hc g x.val x.property

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002ActualNormalizedCoverFirstTensor
open OriginalASDMeasuredPRO002ActualFreeOrbitTensorGerms
open OriginalASDMeasuredPRO002ActualFiniteDeckIdentity
open OriginalASDMeasuredPRO002UniformFullAxisCores
open OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
universe u

local instance (p : ℕ) : NormedAddCommGroup (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- This is the literal normalized first covariant tensor, with the same
reference and weight. It is kept separate from any scalar or two-form
projection so that finite deck averaging preserves all its tensor slots. -/
def actualNormalizedCoverTensorOperator
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) (z : Model 4) :=
  actualOriginalCoverFirstJetTensor S hGeom s p B theta z +
    (f z)⁻¹ • actualCoverFirstJetScalarSymbol p (fderiv ℝ f z) (theta z)

private theorem actual_cover_first_tensor_add
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (theta eta : Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) (z : Model 4)
    (hTheta : DifferentiableAt ℝ theta z) (hEta : DifferentiableAt ℝ eta z) :
    actualOriginalCoverFirstJetTensor S hGeom s p B (fun y => theta y + eta y) z =
      actualOriginalCoverFirstJetTensor S hGeom s p B theta z +
      actualOriginalCoverFirstJetTensor S hGeom s p B eta z := by
  have hDerivative := (hTheta.hasFDerivAt.add hEta.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => theta y + eta y) z = fderiv ℝ theta z + fderiv ℝ eta z at hDerivative
  unfold actualOriginalCoverFirstJetTensor
  rw [hDerivative,←map_add]
  congr 1
  funext alpha
  simp only [ContinuousLinearMap.add_apply,add_apply,Pi.add_apply,map_add,smul_add,
    Finset.sum_add_distrib]
  abel

private theorem actual_cover_first_tensor_smul
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (theta : Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) (z : Model 4)
    (hTheta : DifferentiableAt ℝ theta z) (a : ℝ) :
    actualOriginalCoverFirstJetTensor S hGeom s p B (fun y => a • theta y) z =
      a • actualOriginalCoverFirstJetTensor S hGeom s p B theta z := by
  have hDerivative := (hTheta.hasFDerivAt.const_smul a).fderiv
  change fderiv ℝ (fun y => a • theta y) z = a • fderiv ℝ theta z at hDerivative
  unfold actualOriginalCoverFirstJetTensor
  rw [hDerivative,←map_smul]
  congr 1
  funext alpha
  simp only [ContinuousLinearMap.smul_apply,_root_.smul_apply,map_smul,
    Pi.smul_apply,smul_add,smul_sub,Finset.smul_sum,smul_smul,mul_comm]

private theorem actual_cover_scalar_symbol_add (p : ℕ)
    (df : Model 4 →L[ℝ] ℝ)
    (theta eta : ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    actualCoverFirstJetScalarSymbol p df (theta + eta) =
      actualCoverFirstJetScalarSymbol p df theta +
      actualCoverFirstJetScalarSymbol p df eta := by
  unfold actualCoverFirstJetScalarSymbol
  rw [←map_add]
  congr 1
  funext alpha
  simp only [add_apply,smul_add,Pi.add_apply]

private theorem actual_cover_scalar_symbol_smul (p : ℕ)
    (df : Model 4 →L[ℝ] ℝ)
    (theta : ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) (a : ℝ) :
    actualCoverFirstJetScalarSymbol p df (a • theta) =
      a • actualCoverFirstJetScalarSymbol p df theta := by
  unfold actualCoverFirstJetScalarSymbol
  rw [←map_smul]
  congr 1
  funext alpha
  simp only [_root_.smul_apply,Pi.smul_apply,smul_smul,mul_comm]

private theorem actual_normalized_cover_tensor_add
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ)
    (theta eta : Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) (z : Model 4)
    (hTheta : DifferentiableAt ℝ theta z) (hEta : DifferentiableAt ℝ eta z) :
    actualNormalizedCoverTensorOperator S hGeom s p B f (fun y => theta y + eta y) z =
      actualNormalizedCoverTensorOperator S hGeom s p B f theta z +
      actualNormalizedCoverTensorOperator S hGeom s p B f eta z := by
  unfold actualNormalizedCoverTensorOperator
  rw [actual_cover_first_tensor_add S hGeom s p B theta eta z hTheta hEta,
    actual_cover_scalar_symbol_add,smul_add]
  abel

private theorem actual_normalized_cover_tensor_smul
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) (z : Model 4)
    (hTheta : DifferentiableAt ℝ theta z) (a : ℝ) :
    actualNormalizedCoverTensorOperator S hGeom s p B f (fun y => a • theta y) z =
      a • actualNormalizedCoverTensorOperator S hGeom s p B f theta z := by
  unfold actualNormalizedCoverTensorOperator
  rw [actual_cover_first_tensor_smul S hGeom s p B theta z hTheta a,
    actual_cover_scalar_symbol_smul,smul_add]
  simp only [smul_smul,mul_comm]

/-- Finite averaging is performed inside the actual full covariant tensor
operator. In particular its lower connection and logarithmic weight terms
are not replaced by a principal symbol. -/
theorem same_normalized_cover_tensor_preserves_every_smooth_finite_linear_combination
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ) {I : Type*} (t : Finset I) (a : I → ℝ)
    (theta : I → Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hTheta : ∀ i ∈ t, ContDiff ℝ ∞ (theta i)) (z : Model 4) :
    actualNormalizedCoverTensorOperator S hGeom s p B f
        (fun y => ∑ i ∈ t, a i • theta i y) z =
      ∑ i ∈ t, a i • actualNormalizedCoverTensorOperator S hGeom s p B f (theta i) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty,zero_smul] using
        actual_normalized_cover_tensor_smul S hGeom s p B f (fun _ => 0) z
          (differentiableAt_const _) 0
  | @insert i t hi ih =>
      have ht (j : I) (hj : j ∈ t) := hTheta j (Finset.mem_insert_of_mem hj)
      have hiSmooth := hTheta i (Finset.mem_insert_self i t)
      have hSum : ContDiff ℝ ∞ (fun y => ∑ j ∈ t, a j • theta j y) :=
        ContDiff.sum fun j hj => (ht j hj).const_smul (a j)
      simp only [Finset.sum_insert hi]
      rw [actual_normalized_cover_tensor_add S hGeom s p B f _ _ z
        ((hiSmooth.const_smul (a i)).differentiable (by simp) z)
        (hSum.differentiable (by simp) z),
        actual_normalized_cover_tensor_smul S hGeom s p B f (theta i) z
          (hiSmooth.differentiable (by simp) z) (a i),ih ht]

/-- The same reference B and regular f have their genuine covariant deck
naturality on every smooth full rank-one cover test. The proof descends
compact equivariant germs into the actual native core and reads the same
normalized first tensor's original orbifold lift. The finite action is the
already supplied actual action, identified by both integer coding maps. -/
theorem actual_source_frames_make_the_same_normalized_reference_row_deck_natural
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (isR : Bool → Prop)
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (hWeight : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
      (hInverse : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹)),
      (∀ q, 0 < S.weight q) →
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let V := Model 4
        let U := ASDGeometry.uniformizingSource S.completion nu C.chart
        let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
        let Fc1 := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
        let Fc2 := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel
        let A1 := EuclideanSpace ℝ
          (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1)
        let A2 := EuclideanSpace ℝ
          (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
        ∃ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
          (f : V → ℝ),
          ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
            S.reference.val.val S.nativeAdjoint B ∧
          ContDiffOn ℝ ∞ f U ∧ (∀ z ∈ U, 0 < f z) ∧
          (∀ z : Z, f z.val = S.weight (ASDAdjoint.coverPoint nu C.chart z)) ∧
          ∀ (G : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype G],
            (∀ g : G, ∃ j : ℤ,
              (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
              (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) →
            (∀ j : ℤ, ∃ g : G,
              (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
              (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) →
            ∀ (coord1 : Fc1 ≃L[ℝ] A1) (coord2 : Fc2 ≃L[ℝ] A2)
              (R1 : G →* (A1 ≃ₗᵢ[ℝ] A1)) (R2 : G →* (A2 ≃ₗᵢ[ℝ] A2)),
              (∀ (g : G) (T : Fc1), R1 g (coord1 T) = coord1
                (g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                  (T.compContinuousLinearMap (fun _ =>
                    g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
              (∀ (g : G) (T : Fc2), R2 g (coord2 T) = coord2
                (g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                  (T.compContinuousLinearMap (fun _ =>
                    g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
              let P := fun (c : V → A1) (z : V) => coord2
                (actualOriginalCoverFirstJetTensor S hGeom s 1 B
                    (fun y => coord1.symm (c y)) z +
                  (f z)⁻¹ • actualCoverFirstJetScalarSymbol 1
                    (fderiv ℝ f z) (coord1.symm (c z)))
              ∀ (c : V → A1), ContDiff ℝ ∞ c → ∀ (g : G) (x : Z),
                P (fun z => R1 g (c (g.val.1.symm z))) x.val =
                  R2 g (P c (g.val.1.symm x.val)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hWeight hInverse hPositive s C V U Z Fc1 Fc2 A1 A2
  obtain ⟨B,f,hB,hf,hPositiveF,hValueF,_hDeckF,hNativeRows⟩ :=
    same_original_reference_and_weight_give_the_literal_normalized_cover_first_tensor
      S hGeom hP isR hRegular hWeight hInverse hPositive s
  refine ⟨B,f,hB,hf,hPositiveF,hValueF,?_⟩
  exact OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality.same_given_normalized_native_rows_are_deck_natural S hFrame hGeom s B f hNativeRows

/-- The already identified actual covariant deck law commutes with the
literal finite average used by the native return. This retains the full
reference connection, regular weight, and every output tensor slot. -/
theorem same_actual_normalized_tensor_commutes_with_its_literal_finite_deck_average
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ)
    {F H G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Group G] [Fintype G]
    (coord1 : (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) ≃L[ℝ] F)
    (coord2 : (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4)
      ASDAdjoint.AdjointModel) ≃L[ℝ] H)
    (D : G →* (Model 4 ≃ₗᵢ[ℝ] Model 4))
    (R1 : G →* (F ≃ₗᵢ[ℝ] F)) (R2 : G →* (H ≃ₗᵢ[ℝ] H))
    (Z : Set (Model 4)) :
    let P := fun (c : Model 4 → F) (z : Model 4) => coord2
      (actualNormalizedCoverTensorOperator S hGeom s p B f
        (fun y => coord1.symm (c y)) z)
    (∀ (c : Model 4 → F), ContDiff ℝ ∞ c → ∀ (g : G) (x : Model 4), x ∈ Z →
      P (fun z => R1 g (c ((D g).symm z))) x =
        R2 g (P c ((D g).symm x))) →
    ∀ (c : Model 4 → F), ContDiff ℝ ∞ c → ∀ x ∈ Z,
      P (fun z => (Fintype.card G : ℝ)⁻¹ •
          ∑ g : G, R1 g (c ((D g).symm z))) x =
        (Fintype.card G : ℝ)⁻¹ •
          ∑ g : G, R2 g (P c ((D g).symm x)) := by
  classical
  intro P hNatural c hc x hx
  let theta : G → Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel :=
    fun g z => coord1.symm (R1 g (c ((D g).symm z)))
  have hTheta (g : G) : ContDiff ℝ ∞ (theta g) :=
    coord1.symm.contDiff.comp ((R1 g).toContinuousLinearEquiv.contDiff.comp
      (hc.comp (D g).symm.toContinuousLinearEquiv.contDiff))
  have hInput : (fun z => coord1.symm ((Fintype.card G : ℝ)⁻¹ •
      ∑ g : G, R1 g (c ((D g).symm z)))) =
      (fun z => ∑ g : G, (Fintype.card G : ℝ)⁻¹ • theta g z) := by
    funext z
    simp only [map_smul,map_sum,Finset.smul_sum,theta]
  change coord2 (actualNormalizedCoverTensorOperator S hGeom s p B f
    (fun z => coord1.symm ((Fintype.card G : ℝ)⁻¹ •
      ∑ g : G, R1 g (c ((D g).symm z)))) x) = _
  rw [hInput,same_normalized_cover_tensor_preserves_every_smooth_finite_linear_combination
    S hGeom s p B f Finset.univ (fun _ => (Fintype.card G : ℝ)⁻¹)
    theta (fun g _ => hTheta g) x]
  simp only [map_sum,map_smul,←Finset.smul_sum]
  apply congrArg ((Fintype.card G : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro g _
  exact hNatural c hc g x hx

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNormalizedReferencePlateau.lean -/
section
noncomputable section
open Set Function Filter Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedReferencePlateau
universe u

/-- Local equality of the literal tensor input determines the entire
normalized reference row, including its unchanged zero-order terms. -/
theorem same_normalized_reference_tensor_row_depends_on_the_same_actual_germ
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ)
    (theta eta : Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) (z : Model 4)
    (h : theta =ᶠ[𝓝 z] eta) :
    actualNormalizedCoverTensorOperator S hGeom s p B f theta z =
      actualNormalizedCoverTensorOperator S hGeom s p B f eta z := by
  have hv := h.eq_of_nhds
  have hd : fderiv ℝ theta z = fderiv ℝ eta z := h.fderiv_eq
  unfold actualNormalizedCoverTensorOperator actualOriginalCoverFirstJetTensor
  rw [hd,hv]

/-- The actual retained plateau eliminates the derivative of eta on the
same physical chi support. The finite averaging and reference coefficients
are exactly those of the native return, including the original weight. -/
theorem same_retained_plateau_commutes_with_the_actual_averaged_reference_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ)
    {F H G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Group G] [Fintype G]
    (coord1 : (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) ≃L[ℝ] F)
    (coord2 : (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4)
      ASDAdjoint.AdjointModel) ≃L[ℝ] H)
    (D : G →* (Model 4 ≃ₗᵢ[ℝ] Model 4))
    (R1 : G →* (F ≃ₗᵢ[ℝ] F)) (R2 : G →* (H ≃ₗᵢ[ℝ] H))
    (Z : Set (Model 4)) (chi eta : Model 4 → ℝ)
    (hEta : ContDiff ℝ ∞ eta)
    (hPlateau : tsupport chi ⊆ interior {z | eta z = 1})
    (hChiDeck : ∀ (g : G) (z : Model 4), chi (D g z) = chi z) :
    let P := fun (c : Model 4 → F) (z : Model 4) => coord2
      (actualNormalizedCoverTensorOperator S hGeom s p B f
        (fun y => coord1.symm (c y)) z)
    (∀ (c : Model 4 → F), ContDiff ℝ ∞ c → ∀ (g : G) (x : Model 4), x ∈ Z →
      P (fun z => R1 g (c ((D g).symm z))) x = R2 g (P c ((D g).symm x))) →
    ∀ (c : Model 4 → F), ContDiff ℝ ∞ c → ∀ x ∈ Z,
      chi x • P (fun z => (Fintype.card G : ℝ)⁻¹ •
          ∑ g : G, R1 g (eta ((D g).symm z) • c ((D g).symm z))) x =
        chi x • ((Fintype.card G : ℝ)⁻¹ •
          ∑ g : G, R2 g (P c ((D g).symm x))) := by
  classical
  intro P hNatural c hc x hx
  by_cases hZero : chi x = 0
  · simp only [hZero,zero_smul]
  have hAverage := same_actual_normalized_tensor_commutes_with_its_literal_finite_deck_average
    S hGeom s p B f coord1 coord2 D R1 R2 Z hNatural
    (fun z => eta z • c z) (hEta.smul hc) x hx
  change P (fun z => (Fintype.card G : ℝ)⁻¹ •
      ∑ g : G,R1 g (eta ((D g).symm z) • c ((D g).symm z))) x =
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G,R2 g (P (fun z => eta z • c z) ((D g).symm x)) at hAverage
  rw [hAverage]
  apply congrArg (chi x • ·)
  apply congrArg ((Fintype.card G : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro g _
  apply congrArg (R2 g)
  have hPre : chi ((D g).symm x) ≠ 0 := by
    have h := hChiDeck g ((D g).symm x)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h ▸ hZero
  have hNear : eta =ᶠ[𝓝 ((D g).symm x)] (fun _ => 1) :=
    mem_interior_iff_mem_nhds.mp (hPlateau (subset_tsupport chi hPre))
  apply congrArg coord2
  apply same_normalized_reference_tensor_row_depends_on_the_same_actual_germ
  filter_upwards [hNear] with y hy
  rw [hy,one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedReferencePlateau

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNormalizedReferencePlateau.lean -/
