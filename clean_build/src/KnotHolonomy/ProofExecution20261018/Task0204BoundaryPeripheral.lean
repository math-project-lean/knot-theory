import KnotHolonomy.ProofExecution20261018.Task0204BoundaryAnnular

/-!
Remaining-five foundation of the same original 02.04 boundary transport.
All public headers and the other five declarations are preserved; core-one diagnostics repaired.
The Annular prerequisite is ROOT-adopted and consumed through its public API.
This remaining slice is uncompiled and claims no original Goal completion.
Relative diagnostic files record writes reached only, not proof acceptance.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.KnotExteriorRetraction
open KnotHolonomy.Family.KnotExteriorPolarCoordinates
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular
open KnotHolonomy.Family.KnotExteriorPeripheralLoops

#eval do
  IO.FS.createDirAll "_tmp_boundary_peripheral_remaining"
  IO.FS.writeFile "_tmp_boundary_peripheral_remaining/stage_00.txt" "ELAB_STAGE_REMAINING_00_IMPORTS_AND_OPTIONS\n"
  IO.println "ELAB_STAGE_REMAINING_00_IMPORTS_AND_OPTIONS"
  (← IO.getStdout).flush

private def tubeBasedTorusLoop (L : KnotType.Representative)
    (small : C(Circle, ↥(tubePart L)))
    (βtube : Path (small 1) (canonicalTubePoint L)) : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
  (((βtube.symm.trans (positiveLoop.map small.continuous)).trans βtube).map
    (tubeTorusMap L).continuous).cast
      (tubeTorusMap_canonical L).symm (tubeTorusMap_canonical L).symm

#eval do
  IO.FS.createDirAll "_tmp_boundary_peripheral_remaining"
  IO.FS.writeFile "_tmp_boundary_peripheral_remaining/stage_01.txt" "ELAB_STAGE_REMAINING_01_TUBE_BASED_TORUS_LOOP\n"
  IO.println "ELAB_STAGE_REMAINING_01_TUBE_BASED_TORUS_LOOP"
  (← IO.getStdout).flush

def tubeBasedClass (L : KnotType.Representative)
    (small : C(Circle, ↥(tubePart L)))
    (βtube : Path (small 1) (canonicalTubePoint L)) : TorusGroup :=
  FundamentalGroup.fromPath ⟦tubeBasedTorusLoop L small βtube⟧

#eval do
  IO.FS.createDirAll "_tmp_boundary_peripheral_remaining"
  IO.FS.writeFile "_tmp_boundary_peripheral_remaining/stage_02.txt" "ELAB_STAGE_REMAINING_02_TUBE_BASED_CLASS\n"
  IO.println "ELAB_STAGE_REMAINING_02_TUBE_BASED_CLASS"
  (← IO.getStdout).flush

/-- An abstract based tube loop deforms to its pointwise torus projection.
The caller supplies the literal projected loop equality, not a transport conclusion. -/
private theorem tube_loop_radial_boundary_homotopic
    (L : KnotType.Representative)
    (p : Path (canonicalTubePoint L) (canonicalTubePoint L))
    (q : Path ((1 : Circle), (1 : Circle)) (1, 1))
    (hq : ∀ t : unitInterval, q t = tubeTorusMap L (p t)) :
    (p.map (continuous_subtype_val : Continuous
      (Subtype.val : ↥(tubePart L) → KnotComplement.Complement L))).Homotopic
      (q.map (boundaryComplementMap L).continuous) := by
  have hpair : Continuous (fun z : unitInterval × unitInterval => (z.1, p z.2)) :=
    continuous_fst.prodMk (p.continuous.comp continuous_snd)
  have hraw := Continuous.comp'
    (f := fun z : unitInterval × unitInterval => (z.1, p z.2))
    (g := fun z : unitInterval × ↥(tubePart L) => tubeDeformation L z.1 z.2)
    (tubeDeformation_continuous L) hpair
  have hbase : (canonicalTubePoint L).val ∈ exteriorPart L :=
    (boundaryToExterior L (1, 1)).property
  refine ⟨{
    toFun := fun z => tubeDeformation L z.1 (p z.2)
    continuous_toFun := hraw.congr (fun _ => rfl)
    map_zero_left := fun t => by
      change tubeDeformation L 0 (p t) = (p t : KnotComplement.Complement L)
      exact tubeDeformation_zero L (p t)
    map_one_left := fun t => by
      change tubeDeformation L 1 (p t) = boundaryToComplement L (q t)
      exact (tubeDeformation_one_eq_boundary L (p t)).trans
        (congrArg (boundaryToComplement L) (hq t).symm)
    prop' := fun τ t ht => by
      rcases ht with ht | ht
      · subst t
        change tubeDeformation L τ (p 0) = (p 0 : KnotComplement.Complement L)
        rw [p.source]
        exact tubeDeformation_boundary L τ (canonicalTubePoint L) hbase
      · have ht1 : t = 1 := Set.mem_singleton_iff.mp ht
        subst t
        change tubeDeformation L τ (p 1) = (p 1 : KnotComplement.Complement L)
        rw [p.target]
        exact tubeDeformation_boundary L τ (canonicalTubePoint L) hbase
  }⟩

/-- Radial deformation produces the actual boundary map for this same based loop. -/
theorem tube_based_boundary (L : KnotType.Representative)
    (small : C(Circle, ↥(tubePart L)))
    (βtube : Path (small 1) (canonicalTubePoint L)) :
    boundaryComplementHom L (tubeBasedClass L small βtube) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath
        (βtube.map (continuous_subtype_val : Continuous (Subtype.val : ↥(tubePart L) → _)))
        (FundamentalGroup.fromPath ⟦(positiveLoop.map small.continuous).map
          (continuous_subtype_val : Continuous (Subtype.val : ↥(tubePart L) → _))⟧) := by
  let ℓ : Path (small 1) (small 1) := positiveLoop.map small.continuous
  let β : Path (small 1).val (canonicalTubePoint L).val :=
    βtube.map (continuous_subtype_val : Continuous
      (Subtype.val : ↥(tubePart L) → KnotComplement.Complement L))
  let basedTube : Path (canonicalTubePoint L) (canonicalTubePoint L) :=
    (βtube.symm.trans ℓ).trans βtube
  let basedTorus : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
    tubeBasedTorusLoop L small βtube
  have hprojection : ∀ t : unitInterval,
      basedTorus t = tubeTorusMap L (basedTube t) := fun _ => rfl
  have hradial := tube_loop_radial_boundary_homotopic L basedTube basedTorus hprojection
  change Path.Homotopic.Quotient.mk (basedTorus.map (boundaryComplementMap L).continuous) =
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk β.symm)
      (Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk (ℓ.map continuous_subtype_val))
        (Path.Homotopic.Quotient.mk β))
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  have h := hradial
  dsimp only [basedTube] at h
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h
  exact Path.Homotopic.Quotient.eq.mpr
    (h.symm.trans (Path.Homotopic.trans_assoc β.symm
      (ℓ.map (continuous_subtype_val : Continuous
        (Subtype.val : ↥(tubePart L) → KnotComplement.Complement L))) β))

#eval do
  IO.FS.createDirAll "_tmp_boundary_peripheral_remaining"
  IO.FS.writeFile "_tmp_boundary_peripheral_remaining/stage_03.txt" "ELAB_STAGE_REMAINING_03_TUBE_BASED_BOUNDARY\n"
  IO.println "ELAB_STAGE_REMAINING_03_TUBE_BASED_BOUNDARY"
  (← IO.getStdout).flush

/-- Positive core action of the original movie is supplied by its actual wrapper;
no core-degree conclusion is assumed. -/
theorem tube_based_core_one
    (K L : KnotType.Representative) (e : C(KnotType.S3, KnotType.S3))
    (σ : C(Circle, Circle)) (hσone : σ 1 = 1)
    (hσloop : ((positiveLoop.map σ.continuous).cast hσone.symm hσone.symm).Homotopic
      positiveLoop)
    (hpoint : ∀ z : Circle, e (K z) = L (σ z))
    (r : ℝ) (hr : 0 < r)
    (hgood : ∀ (z : Circle) (v : E2), ‖v‖ ≤ r →
      e (tubeMap K (z, v)) ∈ closedTube L)
    (small : C(Circle, ↥(tubePart L)))
    (hsmall : ∀ z : Circle, ((small z).val : KnotType.S3) =
      e (tubeMap K (z, r • circleCoordinates 1)))
    (βtube : Path (small 1) (canonicalTubePoint L)) :
    (torusDeckEquiv (tubeBasedClass L small βtube)).toAdd.2 = 1 := by
  let ℓ := positiveLoop.map small.continuous
  let βT : Path (tubeTorusMap L (small 1)) (1, 1) :=
    (βtube.map (tubeTorusMap L).continuous).cast rfl (tubeTorusMap_canonical L).symm
  let ℓT := ℓ.map (tubeTorusMap L).continuous
  let basedTorus := tubeBasedTorusLoop L small βtube
  have hTmap : basedTorus = (βT.symm.trans ℓT).trans βT := by
    have hinner := Path.map_trans βtube.symm ℓ (tubeTorusMap L).continuous
    rw [← Path.map_symm] at hinner
    have h := (Path.map_trans (βtube.symm.trans ℓ) βtube (tubeTorusMap L).continuous).trans
      (congrArg (fun p : Path (tubeTorusMap L (canonicalTubePoint L))
          (tubeTorusMap L (small 1)) =>
        p.trans (βtube.map (tubeTorusMap L).continuous)) hinner)
    apply Path.ext
    funext t
    exact congrFun (congrArg (fun p : Path (tubeTorusMap L (canonicalTubePoint L))
        (tubeTorusMap L (canonicalTubePoint L)) => (p : unitInterval → TorusSource)) h) t
  let g : C(Circle, Circle) :=
    ⟨fun z => (tubeTorusMap L (small z)).1,
      continuous_fst.comp ((tubeTorusMap L).continuous.comp small.continuous)⟩
  let gnorm : C(Circle, Circle) :=
    ⟨fun z => g z * (g 1)⁻¹, g.continuous.mul continuous_const⟩
  let βcore : Path (g 1) 1 := βT.map continuous_fst
  let φ : C(unitInterval × Circle, Source) :=
    { toFun := fun z => (z.2, ((1 - (z.1 : ℝ)) * r) • circleCoordinates 1)
      continuous_toFun := continuous_snd.prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).smul continuous_const) }
  let T : C(Source, KnotType.S3) := ⟨tubeMap K, (tubeMap_contMDiff K).continuous⟩
  let E : C(unitInterval × Circle, KnotType.S3) := e.comp (T.comp φ)
  have hE : ∀ z, E z ∈ closedTube L := by
    intro z
    apply hgood
    rw [norm_smul, circleCoordinates_norm, mul_one,
      Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr z.1.property.2) hr.le)]
    nlinarith [z.1.property.1]
  let P : C(unitInterval × Circle, ClosedTubeSource L) :=
    ⟨fun z => (closedTubeHomeomorph L).symm ⟨E z, hE z⟩,
      (closedTubeHomeomorph L).symm.continuous.comp (E.continuous.subtype_mk hE)⟩
  have hPzero : ∀ z : Circle, (P (0, z) : Source).1 = g z := by
    intro z
    change ((closedTubeHomeomorph L).symm ⟨E (0, z), hE (0, z)⟩ : Source).1 =
      ((closedTubeHomeomorph L).symm
        ⟨(small z).val, (small z).property⟩ : Source).1
    have he : (⟨E (0, z), hE (0, z)⟩ : ↥(closedTube L)) =
        ⟨((small z).val : KnotType.S3), (small z).property⟩ := by
      apply Subtype.ext
      rw [hsmall z]
      change e (tubeMap K (z, ((1 - (0 : ℝ)) * r) • circleCoordinates 1)) =
        e (tubeMap K (z, r • circleCoordinates 1))
      simp only [sub_zero, one_mul]
    exact congrArg (fun p : ↥(closedTube L) =>
      ((closedTubeHomeomorph L).symm p : Source).1) he
  have hPone : ∀ z : Circle,
      (P (1, z) : Source) = (σ z, 0) := by
    intro z
    let z₀ : ClosedTubeSource L :=
      ⟨(σ z, 0), by
        change ‖(0 : E2)‖ ≤ tubeRadius L
        simp only [norm_zero]
        exact (tubeRadius_pos L).le⟩
    have he : closedTubeHomeomorph L (P (1, z)) = closedTubeHomeomorph L z₀ := by
      apply Subtype.ext
      have hrec : (closedTubeHomeomorph L (P (1, z)) : KnotType.S3) = E (1, z) :=
        congrArg (fun p : ↥(closedTube L) => (p : KnotType.S3))
          ((closedTubeHomeomorph L).apply_symm_apply ⟨E (1, z), hE (1, z)⟩)
      rw [hrec, closedTubeHomeomorph_apply]
      change e
        (tubeMap K (z, ((1 - (1 : ℝ)) * r) • circleCoordinates 1)) =
          tubeMap L (σ z, 0)
      simp only [sub_self, zero_mul, zero_smul, tubeMap_zero]
      exact hpoint z
    exact congrArg (fun v : ClosedTubeSource L => (v : Source))
      ((closedTubeHomeomorph L).injective he)
  let N : gnorm.Homotopy ⟨σ,
      σ.continuous⟩ :=
    { toFun := fun z => (P z : Source).1 * ((P (z.1, 1) : Source).1)⁻¹
      continuous_toFun :=
        (continuous_fst.comp (continuous_subtype_val.comp P.continuous)).mul
          ((continuous_fst.comp (continuous_subtype_val.comp
            (P.continuous.comp (continuous_fst.prodMk continuous_const)))).inv)
      map_zero_left := fun z => by rw [hPzero, hPzero] <;> rfl
      map_one_left := fun z => by rw [hPone, hPone, hσone] <;> simp }
  have hNbase : ∀ τ : unitInterval, N (τ, 1) = 1 := by
    intro τ
    change (P (τ, 1) : Source).1 * ((P (τ, 1) : Source).1)⁻¹ = 1
    exact mul_inv_cancel _
  have hgnorm : gnorm 1 = 1 := by
    change g 1 * (g 1)⁻¹ = 1
    exact mul_inv_cancel _
  let normalizedLoop : Path (1 : Circle) 1 :=
    (positiveLoop.map gnorm.continuous).cast hgnorm.symm hgnorm.symm
  have hNloop : normalizedLoop.Homotopic ((positiveLoop.map σ.continuous).cast hσone.symm hσone.symm) := by
    refine ⟨{
      toFun := fun z => N (z.1, positiveLoop z.2)
      continuous_toFun := N.continuous.comp
        (continuous_fst.prodMk (positiveLoop.continuous.comp continuous_snd))
      map_zero_left := fun t => N.apply_zero _
      map_one_left := fun t => N.apply_one _
      prop' := fun τ t ht => by
        rcases ht with ht | ht
        · subst t
          change N (τ, positiveLoop 0) = normalizedLoop 0
          rw [positiveLoop.source, normalizedLoop.source]
          exact hNbase τ
        · have ht1 : t = 1 := Set.mem_singleton_iff.mp ht
          subst t
          change N (τ, positiveLoop 1) = normalizedLoop 1
          rw [positiveLoop.target, normalizedLoop.target]
          exact hNbase τ
    }⟩
  let G : g.Homotopy gnorm :=
    { toFun := fun z => βcore z.1 * (g z.2 * (g 1)⁻¹)
      continuous_toFun := (βcore.continuous.comp continuous_fst).mul
        ((g.continuous.comp continuous_snd).mul continuous_const)
      map_zero_left := fun z => by
        change βcore 0 * (g z * (g 1)⁻¹) = g z
        rw [βcore.source, ← mul_assoc, mul_comm (g 1) (g z), mul_assoc,
          mul_inv_cancel, mul_one]
      map_one_left := fun z => by
        change βcore 1 * (g z * (g 1)⁻¹) = g z * (g 1)⁻¹
        rw [βcore.target, one_mul] }
  have hGpath : (G.evalAt 1).cast rfl hgnorm.symm = βcore := by
    apply Path.ext
    funext τ
    change βcore τ * (g 1 * (g 1)⁻¹) = βcore τ
    simp
  have hcore : (positiveLoop.map g.continuous).Homotopic
      ((βcore.trans positiveLoop).trans βcore.symm) := by
    have h := free_homotopy_loop_conjugation G positiveLoop
    have he : (((G.evalAt 1).trans (positiveLoop.map gnorm.continuous)).trans
        (G.evalAt 1).symm) =
        ((((G.evalAt 1).cast rfl hgnorm.symm).trans normalizedLoop).trans
          ((G.evalAt 1).cast rfl hgnorm.symm).symm) := by
      apply Path.ext
      funext t
      rfl
    rw [he, hGpath] at h
    exact h.trans (((Path.Homotopic.refl βcore).hcomp
      (hNloop.trans hσloop)).hcomp (Path.Homotopic.refl βcore.symm))
  have hcoreclass : FundamentalGroup.fromPath ⟦basedTorus.map continuous_fst⟧ = positiveClass := by
    rw [hTmap, Path.map_trans, Path.map_trans, ← Path.map_symm]
    have hproj : ℓT.map continuous_fst = positiveLoop.map g.continuous := by
      apply Path.ext
      funext t
      rfl
    rw [hproj]
    have ht := fundamental_group_transport_of_conjugation βcore
      (positiveLoop.map g.continuous) positiveLoop hcore
    change Path.Homotopic.Quotient.mk
      ((βcore.symm.trans (positiveLoop.map g.continuous)).trans βcore) =
        Path.Homotopic.Quotient.mk positiveLoop
    change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk βcore.symm)
      (Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk (positiveLoop.map g.continuous))
        (Path.Homotopic.Quotient.mk βcore)) = _ at ht
    exact (Path.Homotopic.Quotient.eq.mpr
      (Path.Homotopic.trans_assoc _ _ _)).trans ht
  change (circlePi1EquivInt (FundamentalGroup.fromPath ⟦basedTorus.map continuous_fst⟧)).toAdd = 1
  rw [hcoreclass, positive_generator_normalization]
  rfl

#eval do
  IO.FS.createDirAll "_tmp_boundary_peripheral_remaining"
  IO.FS.writeFile "_tmp_boundary_peripheral_remaining/stage_04.txt" "ELAB_STAGE_REMAINING_04_TUBE_BASED_CORE_ONE\n"
  IO.println "ELAB_STAGE_REMAINING_04_TUBE_BASED_CORE_ONE"
  (← IO.getStdout).flush

theorem transport_concatenation
    {X : Type*} [TopologicalSpace X] {x y z : X}
    (α : Path x y) (β : Path y z) (γ : Path x z)
    (ℓsource : Path x x) (ℓsmall : Path y y)
    (hsmall : FundamentalGroup.fundamentalGroupMulEquivOfPath α
      (FundamentalGroup.fromPath ⟦ℓsource⟧) = FundamentalGroup.fromPath ⟦ℓsmall⟧)
    (hγ : (α.trans β).Homotopic γ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath β (FundamentalGroup.fromPath ⟦ℓsmall⟧) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath ⟦ℓsource⟧) := by
  change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk β.symm)
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ℓsmall)
      (Path.Homotopic.Quotient.mk β)) =
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ.symm)
      (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ℓsource)
        (Path.Homotopic.Quotient.mk γ))
  have hγq := Path.Homotopic.Quotient.eq.mpr hγ
  have hγqs := Path.Homotopic.Quotient.eq.mpr hγ.symm₂
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans] at hγqs
  simp only [Path.Homotopic.Quotient.mk_trans] at hγq
  change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk α.symm)
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ℓsource)
      (Path.Homotopic.Quotient.mk α)) = Path.Homotopic.Quotient.mk ℓsmall at hsmall
  rw [← hγq, ← hγqs, ← hsmall]
  simp only [Path.Homotopic.Quotient.trans_assoc]

#eval do
  IO.FS.createDirAll "_tmp_boundary_peripheral_remaining"
  IO.FS.writeFile "_tmp_boundary_peripheral_remaining/stage_05.txt" "ELAB_STAGE_REMAINING_05_TRANSPORT_CONCATENATION\n"
  IO.println "ELAB_STAGE_REMAINING_05_TRANSPORT_CONCATENATION"
  (← IO.getStdout).flush

#check tubeBasedClass
#check tube_based_boundary
#check tube_based_core_one
#check transport_concatenation
#print axioms tubeBasedClass
#print axioms tube_based_boundary
#print axioms tube_based_core_one
#print axioms transport_concatenation
#print tubeBasedClass
#print tube_based_boundary
#print tube_based_core_one
#print transport_concatenation

end KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
