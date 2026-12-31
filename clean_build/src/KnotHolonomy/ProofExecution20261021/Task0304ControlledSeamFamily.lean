import KnotHolonomy.ProofExecution20261021.Task0304CapPositiveSeamTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section
open scoped Manifold ContDiff _root_.Topology
open Set Function Filter
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceBoundaryAtlas
open KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPlaneDifferential
set_option autoImplicit false
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304ControlledSeamFamily

private def angleReflect (b : ℝ) (x : Plane) : Plane :=
  (b * x 0) • normalVector + x 1 • tangentVector

private def forwardClock (g : ℝ → ℝ) (theta a b : ℝ) (x : Plane) : Plane :=
  (b * g (theta + x 0)) • normalVector + (x 1 - a) • tangentVector

-- Ordinary theorem aliases reuse the exact already checked private calculus.
run_cmd do
  let env ← Lean.getEnv
  let owner := `KnotHolonomy.ProofExecution20261021.Task0304CapPositiveSeamTransition
  let ownerIdx ← (env.getModuleIdx? owner).getDM
    (throwError "M142: defining module is absent")
  let actualImport ← (env.header.modules[ownerIdx.toNat]?).getDM
    (throwError "M142: defining module index is out of range")
  unless actualImport.module == owner do
    throwError "M142: defining module/index disagreement"
  let ty0 ← `(term|
    ∀ {b : ℝ} (hb : b = 1 ∨ b = -1),
    Function.Involutive (angleReflect b))
  let ty1 ← `(term|
    ∀ (b : ℝ),
    ContDiff ℝ ∞ (angleReflect b))
  let ty2 ← `(term|
    ∀ (g : ℝ → ℝ) (theta a b : ℝ) (x : Plane) (hx : x 0 = 0)
        (hne : deriv g theta ≠ 0),
    ∃ L : Plane →L[ℝ] Plane,
          HasFDerivAt (forwardClock g theta a b) L x ∧
            LinearMap.det L.toLinearMap = b * deriv g theta)
  let ty3 ← `(term|
    ∀ (T : TopologicalSpace.Opens ℝ) (z0 z : Circle) (s0 s : T),
    seam_plane_to_native_model
          (((extChartAt (𝓡 1) z0 z) 0) • normalVector + s.val • tangentVector) =
            (extChartAt ((𝓡 1).prod 𝓘(ℝ)) (z0, s0)) (z, s))
  let ty4 ← `(term|
    ∀ (T : TopologicalSpace.Opens ℝ) (z0 z : Circle) (s0 s : T)
        (hz : z ∈ (extChartAt (𝓡 1) z0).source),
    (z, s) ∈ (extChartAt ((𝓡 1).prod 𝓘(ℝ)) (z0, s0)).source)
  let ty5 ← `(term|
    ∀ (S : CompactOrientedSurface.{_})
        (chi1 : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
        (hsmooth : ContMDiffOn ordinaryModel ordinaryModel ∞ chi1.symm chi1.target)
        (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
        (hE : E ∈ S.core.orientation.charts)
        (hsource : ∀ p ∈ chi1.source, p.val ∈ E.source)
        (y : Plane) (hy : y ∈ chi1.target),
    ContDiffAt ℝ ∞ (fun z : Plane => E.extend boundaryModel (chi1.symm z).val) y)
  let requested : Array (Lean.Name × Lean.Name × List Lean.Name × Lean.TSyntax `term) := #[
    (`KnotHolonomy.ProofExecution20261021.Task0304CapPositiveSeamTransition.angleReflect_involutive, `angleReflect_involutive, [], ty0),
    (`KnotHolonomy.ProofExecution20261021.Task0304CapPositiveSeamTransition.angleReflect_contDiff, `angleReflect_contDiff, [], ty1),
    (`KnotHolonomy.ProofExecution20261021.Task0304CapPositiveSeamTransition.forwardClock_hasFDerivAt, `forwardClock_hasFDerivAt, [], ty2),
    (`KnotHolonomy.ProofExecution20261021.Task0304CapPositiveSeamTransition.flat_native_product_forward, `flat_native_product_forward, [], ty3),
    (`KnotHolonomy.ProofExecution20261021.Task0304CapPositiveSeamTransition.native_product_source, `native_product_source, [], ty4),
    (`KnotHolonomy.ProofExecution20261021.Task0304CapPositiveSeamTransition.native_cap_coordinate_contDiffAt, `native_cap_coordinate_contDiffAt, [`v], ty5)
  ]
  let candidates : Array Lean.ConstantInfo := env.toKernelEnv.constants.fold
    (fun acc n ci =>
      if env.getModuleIdxFor? n == some ownerIdx &&
          requested.any (fun r => Lean.privateToUserName n == r.1) then
        acc.push ci
      else acc) #[]
  for (user, newName, levels, aliasType) in requested do
    let matching := candidates.filter (fun ci => Lean.privateToUserName ci.name == user)
    unless matching.size == 1 do
      throwError "M142: expected one owner-verified private theorem: {user}"
    let ci ← (matching[0]?).getDM (throwError "M142: unique theorem disappeared")
    unless Lean.isPrivateName ci.name do
      throwError "M142: selected theorem is not private: {user}"
    match ci with
    | .thmInfo _ => pure ()
    | _ => throwError "M142: selected declaration is not a theorem: {user}"
    unless ci.levelParams == levels do
      throwError "M142: original theorem universe parameters differ: {user}"
    Lean.logInfo m!"M142_CALCULUS_REUSE user={user.toString} kernel={ci.name.toString}"
    let oldId := Lean.mkCIdent ci.name
    let newId := Lean.mkIdent newName
    Lean.Elab.Command.elabCommand (← `(command|
      private theorem $newId:ident : $aliasType:term := by exact @$oldId:ident))

private def angleReflection (b : ℝ) (hb : b = 1 ∨ b = -1) : Plane ≃ₜ Plane where
  toEquiv :=
    { toFun := angleReflect b
      invFun := angleReflect b
      left_inv := angleReflect_involutive hb
      right_inv := angleReflect_involutive hb }
  continuous_toFun := (angleReflect_contDiff b).continuous
  continuous_invFun := (angleReflect_contDiff b).continuous

/-- On a small actual angular arc, orient the given seam chart so that its actual
transition to every point of the given positive cap chart has positive Jacobian.
All surfaces, parameterizations, the physical subset and the original clock stay given. -/
theorem controlled_seam_family
    (S : CompactOrientedSurface.{v})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
    let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
    let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
    let eps := SurfaceOuterCollar.collarWidth f bc
    let q : Circle → Boundary (S := S.core.carrier) := fun z =>
      ⟨S.boundary.map (e z), by rw [← S.boundary.wholeBoundary]; exact ⟨e z, rfl⟩⟩
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      ∀ (K : Set (EuclideanSpace ℝ (Fin 4)))
        [ChartedSpace Plane (ULift.{u} ↥K)]
        [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
        (i : S.core.carrier → EuclideanSpace ℝ (Fin 4)) (hi : Injective i)
        (eta a : ℝ) (heta : 0 < eta) (heta_a : eta < a) (heta_eps : eta < eps - a),
        let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
        ∀ (F : Circle × ↥(Icc (-1 : ℝ) 1) → EuclideanSpace ℝ (Fin 4))
          (hendpoint : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : S.core.carrier),
            F (z, r) = i p → p = SurfaceOuterCollar.curve f bc (q z, a))
          (G : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
          (hmem : ∀ p : Circle × ↥T, G p ∈ K)
          (hopen : _root_.Topology.IsOpenEmbedding
            (fun p : Circle × ↥T => (⟨G p, hmem p⟩ : ↥K)))
          (hpositive : ∀ p : Circle × ↥T, 0 ≤ p.2.val →
            G p = i (SurfaceOuterCollar.curve f bc (q p.1, a + p.2.val)))
          (hnegative : ∀ p : Circle × ↥T, p.2.val ≤ 0 →
            ∃ r : ↥(Icc (-1 : ℝ) 1), G p = F (p.1, r))
          (p0 : Circle × ↥T)
          (chiG : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
          (htarget : chiG.target = seam_plane_to_native_model ⁻¹'
            (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).target)
          (hinverse : ∀ y : Plane, (chiG.symm y).down.val = G
            ((extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).symm (seam_plane_to_native_model y)))
          (hcenter : (ULift.up (⟨G p0, hmem p0⟩ : ↥K) : ULift.{u} ↥K) ∈ chiG.source)
          (hGmax : chiG ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K)),
          ∃ delta : ℝ, 0 < delta ∧ ∃ phase : ℝ, (phase = 1 ∨ phase = -1) ∧
            (∀ theta : ℝ, |theta| < delta →
              p0.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) p0.1).source ∧
              0 < phase * deriv
                (fun t : ℝ => (extChartAt (𝓡 1) p0.1 (p0.1 * Circle.exp t)) 0) theta) ∧
            let R : Plane → Plane := fun x =>
              ((epsilon * phase) * x 0) • normalVector + x 1 • tangentVector
            let arc : Set Circle := (fun theta : ℝ => p0.1 * Circle.exp theta) '' Ioo (-delta) delta
            let U : Set (ULift.{u} ↥K) :=
              (fun p : Circle × ↥T => (ULift.up (⟨G p, hmem p⟩ : ↥K) : ULift.{u} ↥K)) ''
                (arc ×ˢ univ)
            ∃ chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
              chi.source = chiG.source ∩ U ∧
              (ULift.up (⟨G p0, hmem p0⟩ : ↥K) : ULift.{u} ↥K) ∈ chi.source ∧
              (∀ y : Plane, chi.symm y = chiG.symm (R y)) ∧
              chi.target = R ⁻¹' (chiG.target ∩ chiG.symm ⁻¹' U) ∧
              chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) ∧
              ∀ (chi1 : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
                (hsmooth : ContMDiffOn ordinaryModel ordinaryModel ∞ chi1.symm chi1.target)
                (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
                (hE : E ∈ S.core.orientation.charts)
                (hsource : ∀ p ∈ chi1.source, p.val ∈ E.source)
                (hCpositive : ∀ y ∈ chi1.target,
                  0 < LinearMap.det (fderiv ℝ
                    (fun x : Plane => E.extend boundaryModel (chi1.symm x).val) y).toLinearMap)
                (hstrict : ∀ p ∈ chi1.source, f p.val < 1 - a)
                (chiCap : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
                (hcapTarget : chiCap.target ⊆ chi1.target)
                (hcapInverse : ∀ y ∈ chiCap.target,
                  (chiCap.symm y).down.val = i (chi1.symm y).val)
                (hcapMax : chiCap ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K)),
                ∀ y ∈ chi.target, chi.symm y ∈ chiCap.source →
                0 < LinearMap.det (fderiv ℝ (chi.symm.trans chiCap) y).toLinearMap := by
  let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
  let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
  let eps := SurfaceOuterCollar.collarWidth f bc
  let q : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map (e z), by rw [← S.boundary.wholeBoundary]; exact ⟨e z, rfl⟩⟩
  obtain ⟨epsilon, hepsilon, hglobal⟩ :=
    Task0304OriginalCollarOrientationGlobal.original_collar_orientation_global S e
  refine ⟨epsilon, hepsilon, ?_⟩
  intro K cSigma hM i hi eta a heta heta_a heta_eps
  dsimp only
  intro F hendpoint G hmem hopen hpositive hnegative p0 chiG htarget hinverse hcenter hGmax
  let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
  let Sigma : Type u := ULift.{u} ↥K
  let liftG : Circle × ↥T → Sigma := fun p => ULift.up (⟨G p, hmem p⟩ : ↥K)
  let EP := extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0
  let g : ℝ → ℝ := fun t => (extChartAt (𝓡 1) p0.1 (p0.1 * Circle.exp t)) 0
  obtain ⟨delta, hdelta, phase, hphase, hclock⟩ :=
    Task0304NativeCircleChartClockFactor.actual_native_circle_chart_clock_local_phase p0.1
  let b := epsilon * phase
  have hb : b = 1 ∨ b = -1 := by
    rcases hepsilon with he | he <;> rcases hphase with hl | hl <;>
      simp [b, he, hl]
  let R : Plane → Plane := angleReflect b
  let RH : Plane ≃ₜ Plane := angleReflection b hb
  let arc : Set Circle := (fun theta : ℝ => p0.1 * Circle.exp theta) '' Ioo (-delta) delta
  have harc : IsOpen arc :=
    ((isOpenMap_mul_left p0.1).comp isLocalHomeomorph_circleExp.isOpenMap) _ isOpen_Ioo
  let U : Set Sigma := liftG '' (arc ×ˢ univ)
  have hlift : _root_.Topology.IsOpenEmbedding liftG :=
    (Homeomorph.ulift.symm : ↥K ≃ₜ Sigma).isOpenEmbedding.comp hopen
  have hU : IsOpen U := hlift.isOpenMap _ (harc.prod isOpen_univ)
  let restricted := chiG.restr U
  let chi : OpenPartialHomeomorph Sigma Plane := restricted.trans RH.toOpenPartialHomeomorph
  have hchiSource : chi.source = chiG.source ∩ U := by
    change (restricted.trans RH.toOpenPartialHomeomorph).source = chiG.source ∩ U
    rw [OpenPartialHomeomorph.trans_source]
    simp only [Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    exact chiG.restr_source' U hU
  have hchiInverse (y : Plane) : chi.symm y = chiG.symm (R y) := rfl
  have hchiTarget : chi.target = R ⁻¹' (chiG.target ∩ chiG.symm ⁻¹' U) := by
    change (restricted.trans RH.toOpenPartialHomeomorph).target = _
    rw [OpenPartialHomeomorph.trans_target]
    simp only [Homeomorph.toOpenPartialHomeomorph_target, univ_inter]
    change R ⁻¹' (chiG.target ∩ chiG.symm ⁻¹' interior U) = _
    rw [hU.interior_eq]
  have hrestrictedMax : restricted ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma :=
    _root_.restr_mem_maximalAtlas (G := contDiffGroupoid ∞ (𝓡 2)) hGmax hU
  have hRMD : ContMDiff (𝓡 2) (𝓡 2) ∞ R :=
    (angleReflect_contDiff b).contMDiff
  have hchiMax : chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    apply chi.mem_maximalAtlas_of_contMDiffOn
    · intro p hp
      have hpRestricted : p ∈ restricted.source := hp.1
      have hin := contMDiffAt_of_mem_maximalAtlas hrestrictedMax hpRestricted
      have hc := hRMD.contMDiffAt.comp p hin
      exact hc.contMDiffWithinAt
    · intro y hy
      have hyRestricted : R y ∈ restricted.target := hy.2
      have hin := contMDiffAt_symm_of_mem_maximalAtlas hrestrictedMax hyRestricted
      have hc := hin.comp y hRMD.contMDiffAt
      exact hc.contMDiffWithinAt
  have hcenterU : liftG p0 ∈ U := by
    refine ⟨p0, ⟨?_, mem_univ _⟩, rfl⟩
    exact ⟨0, by constructor <;> linarith, by simp⟩
  refine ⟨delta, hdelta, phase, hphase, hclock, chi, hchiSource, ?_,
    hchiInverse, hchiTarget, hchiMax, ?_⟩
  · rw [hchiSource]
    exact ⟨hcenter, hcenterU⟩
  · intro chi1 hsmooth E hE hsource hCpositive hstrict chiCap hcapTarget hcapInverse hcapMax
      y hy hcap
    let point : Sigma := chi.symm y
    let native := EP.symm (seam_plane_to_native_model (R y))
    have hyRestricted : R y ∈ restricted.target := by
      change y ∈ univ ∩ RH.symm ⁻¹' restricted.target at hy
      exact hy.2
    have hyG : R y ∈ chiG.target := hyRestricted.1
    have hyEP : seam_plane_to_native_model (R y) ∈ EP.target := by
      rw [htarget] at hyG
      exact hyG
    have hnative : native ∈ EP.source := EP.map_target hyEP
    have hpointG : point.down.val = G native := by
      rw [show point = chiG.symm (R y) from hchiInverse y]
      exact hinverse (R y)
    have hpointU : point ∈ U := by
      have hm := chi.map_target hy
      rw [hchiSource] at hm
      exact hm.2
    obtain ⟨p, hp, hpval⟩ := hpointU
    have hpnative : p = native := by
      apply hopen.isEmbedding.injective
      apply Subtype.ext
      change G p = G native
      rw [← hpointG]
      exact congrArg (fun t : Sigma => t.down.val) hpval
    rw [hpnative] at hp
    obtain ⟨theta, htheta, hthetaValue⟩ := hp.1
    change p0.1 * Circle.exp theta = native.1 at hthetaValue
    have hthetaAbs : |theta| < delta := abs_lt.mpr htheta
    obtain ⟨hthetaSource, hthetaClock⟩ := hclock theta hthetaAbs
    change 0 < phase * deriv g theta at hthetaClock
    let capValue := chiCap point
    have hcapValue : capValue ∈ chiCap.target := chiCap.map_source hcap
    have hcapNative : point.down.val = i (chi1.symm capValue).val := by
      have hpEq : chiCap.symm capValue = point := chiCap.left_inv hcap
      calc
        point.down.val = (chiCap.symm capValue).down.val :=
          congrArg (fun p : Sigma => p.down.val) hpEq.symm
        _ = i (chi1.symm capValue).val := hcapInverse capValue hcapValue
    have hnativeStrict : f (chi1.symm capValue).val < 1 - a :=
      hstrict _ (chi1.map_target (hcapTarget hcapValue))
    have ha : 0 < a := lt_trans heta heta_a
    have haeps : a < eps := by linarith
    have hatime : a ∈ Icc 0 (2 * SurfaceOuterCollar.uniformTime f bc) := by
      have he := (SurfaceOuterCollar.collarWidth_spec f bc).2.1
      have ht := SurfaceOuterCollar.uniformTime_pos f bc
      constructor <;> linarith
    have hs : 0 < native.2.val := by
      by_contra hn
      obtain ⟨r, hr⟩ := hnegative native (le_of_not_gt hn)
      have hm : F (native.1, r) = i (chi1.symm capValue).val :=
        hr.symm.trans (hpointG.symm.trans hcapNative)
      have hend := hendpoint native.1 r (chi1.symm capValue).val hm
      rw [hend, SurfaceOuterCollar.curve_value f bc (q native.1) hatime] at hnativeStrict
      exact (lt_irrefl (1 - a)) hnativeStrict
    let time := a + native.2.val
    have htime0 : 0 < time := by dsimp [time]; linarith
    have htime : time < eps := by
      have hn := native.2.property.2
      dsimp [time]
      linarith
    have hnativeValue : (chi1.symm capValue).val =
        SurfaceOuterCollar.curve f bc (q native.1, time) := by
      apply hi
      exact hcapNative.symm.trans (hpointG.trans (hpositive native hs.le))
    have hEpoint : SurfaceOuterCollar.curve f bc (q native.1, time) ∈ E.source := by
      rw [← hnativeValue]
      exact hsource _ (chi1.map_target (hcapTarget hcapValue))
    let x0 : Plane := time • tangentVector
    let D : Plane → Plane := forwardClock g theta a b
    let C : Plane → Plane := fun x => E.extend boundaryModel (chi1.symm x).val
    let transition : Plane → Plane := chi.symm.trans chiCap
    let P : Plane → Plane := fun x => E.extend boundaryModel
      (SurfaceOuterCollar.curve f bc (q (native.1 * Circle.exp (x 0)), x 1))
    have hk : deriv g theta ≠ 0 := by
      intro hz
      have hzero : 0 < (0 : ℝ) := by simpa only [hz, mul_zero] using hthetaClock
      exact (lt_irrefl 0) hzero
    obtain ⟨L, hD, hdetD⟩ := forwardClock_hasFDerivAt g theta a b x0 (by simp [x0]) hk
    have hDvalue : D x0 = y := by
      have hEPinv := EP.right_inv hyEP
      have hflat := flat_native_product_forward T p0.1 native.1 p0.2 native.2
      have hf : (g theta) • normalVector + native.2.val • tangentVector = R y := by
        apply seam_plane_to_native_model.injective
        change seam_plane_to_native_model
          (((extChartAt (𝓡 1) p0.1 (p0.1 * Circle.exp theta)) 0) • normalVector +
            native.2.val • tangentVector) = seam_plane_to_native_model (R y)
        rw [hthetaValue, hflat]
        exact hEPinv
      have hRR : R (R y) = y := angleReflect_involutive hb y
      have href := congrArg R hf
      rw [hRR] at href
      simpa [D, forwardClock, x0, time, R, angleReflect] using href
    have hC : ContDiffAt ℝ ∞ C capValue :=
      native_cap_coordinate_contDiffAt S chi1 hsmooth E hE hsource capValue (hcapTarget hcapValue)
    have hT : ContDiffAt ℝ ∞ transition y := by
      have hinner := contMDiffAt_symm_of_mem_maximalAtlas hGmax hyG
      have houter := contMDiffAt_of_mem_maximalAtlas hcapMax hcap
      have hbase : ContDiffAt ℝ ∞ (fun z : Plane => chiCap (chiG.symm z)) (R y) :=
        (houter.comp (R y) hinner).contDiffAt
      exact hbase.comp y (angleReflect_contDiff b).contDiffAt
    have hlocal : P =ᶠ[𝓝 x0] C ∘ transition ∘ D := by
      have hDy : ContinuousAt D x0 := hD.continuousAt
      have hnearTarget : ∀ᶠ x in 𝓝 x0, D x ∈ chi.target :=
        hDy (by rw [hDvalue]; exact chi.open_target.mem_nhds hy)
      have hinvcont : ContinuousAt chi.symm (D x0) := by
        simpa only [hDvalue] using
          chi.continuousOn_symm.continuousAt (chi.open_target.mem_nhds hy)
      have hnearCap : ∀ᶠ x in 𝓝 x0, chi.symm (D x) ∈ chiCap.source :=
        (hinvcont.comp hDy) (by
          simpa only [Function.comp_apply, hDvalue] using chiCap.open_source.mem_nhds hcap)
      have hpi0 : Continuous (fun x : Plane => theta + x 0) := by fun_prop
      have hpi1 : Continuous (fun x : Plane => x 1 - a) := by fun_prop
      have hangle : ∀ᶠ x in 𝓝 x0, theta + x 0 ∈ Ioo (-delta) delta :=
        hpi0.continuousAt (by simpa [x0] using isOpen_Ioo.mem_nhds htheta)
      have hnormal : ∀ᶠ x in 𝓝 x0, x 1 - a ∈ Ioo 0 eta :=
        hpi1.continuousAt (by
          have hn := native.2.property.2
          simpa [x0, time] using isOpen_Ioo.mem_nhds (show native.2.val ∈ Ioo 0 eta from ⟨hs, hn⟩))
      filter_upwards [hnearTarget, hnearCap, hangle, hnormal] with x hxTarget hxCap hxAngle hxNormal
      let sx : T := ⟨x 1 - a, by
        change -eta < x 1 - a ∧ x 1 - a < eta
        exact ⟨by linarith [hxNormal.1], hxNormal.2⟩⟩
      let zx := p0.1 * Circle.exp (theta + x 0)
      have hzSource := (hclock (theta + x 0) (abs_lt.mpr hxAngle)).1
      have hpSource := native_product_source T p0.1 zx p0.2 sx hzSource
      have hflat := flat_native_product_forward T p0.1 zx p0.2 sx
      have hreflect : R (D x) = (g (theta + x 0)) • normalVector + (x 1 - a) • tangentVector := by
        have hb2 : b * b = 1 := by rcases hb with hb1 | hb1 <;> rw [hb1] <;> norm_num
        ext j
        fin_cases j <;> simp [R, D, forwardClock, angleReflect, hb2, ← mul_assoc]
      have hparam : EP.symm (seam_plane_to_native_model (R (D x))) = (zx, sx) := by
        rw [hreflect]
        change EP.symm (seam_plane_to_native_model
          (((extChartAt (𝓡 1) p0.1 zx) 0) • normalVector + sx.val • tangentVector)) = (zx, sx)
        rw [hflat]
        exact EP.left_inv hpSource
      have hambient : (chi.symm (D x)).down.val =
          i (SurfaceOuterCollar.curve f bc (q zx, a + sx.val)) := by
        rw [hchiInverse, hinverse, hparam]
        exact hpositive (zx, sx) hxNormal.1.le
      have hyCap := chiCap.map_source hxCap
      have hcapFormula := hcapInverse (chiCap (chi.symm (D x))) hyCap
      rw [chiCap.left_inv hxCap] at hcapFormula
      have hnativeEq : (chi1.symm (chiCap (chi.symm (D x)))).val =
          SurfaceOuterCollar.curve f bc (q zx, a + sx.val) :=
        hi (hcapFormula.symm.trans hambient)
      change E.extend boundaryModel
          (SurfaceOuterCollar.curve f bc (q (native.1 * Circle.exp (x 0)), x 1)) =
        E.extend boundaryModel (chi1.symm (chiCap (chi.symm (D x)))).val
      rw [hnativeEq]
      have hz : zx = native.1 * Circle.exp (x 0) := by
        dsimp [zx]
        rw [Circle.exp_add, ← mul_assoc, hthetaValue]
      have ht : a + sx.val = x 1 := by dsimp [sx]; ring
      rw [hz, ht]
    have hTvalue : transition (D x0) = capValue := by
      rw [hDvalue]
      rfl
    have hchain : HasFDerivAt P
        ((fderiv ℝ C capValue).comp ((fderiv ℝ transition y).comp L)) x0 := by
      have htop := (hC.differentiableAt (by simp)).hasFDerivAt
      have hmid := (hT.differentiableAt (by simp)).hasFDerivAt
      have hmidD : HasFDerivAt transition (fderiv ℝ transition y) (D x0) := by
        simpa only [hDvalue] using hmid
      have htopD : HasFDerivAt C (fderiv ℝ C capValue) (transition (D x0)) := by
        simpa only [hTvalue] using htop
      have hcomp := htopD.comp x0 (hmidD.comp x0 hD)
      exact hcomp.congr_of_eventuallyEq hlocal
    have hpositiveP : 0 < epsilon * LinearMap.det (fderiv ℝ P x0).toLinearMap :=
      hglobal native.1 time E hE htime0 htime hEpoint
    have hposC := hCpositive capValue (hcapTarget hcapValue)
    have hclockPositive : 0 < epsilon * (b * deriv g theta) := by
      have he2 : epsilon * epsilon = 1 := by rcases hepsilon with rfl | rfl <;> norm_num
      have heq : epsilon * (b * deriv g theta) = phase * deriv g theta := by
        dsimp [b]
        calc
          epsilon * (epsilon * phase * deriv g theta) =
              (epsilon * epsilon) * (phase * deriv g theta) := by ring
          _ = phase * deriv g theta := by rw [he2]; ring
      rw [heq]
      exact hthetaClock
    have hdetIdentity : epsilon * LinearMap.det (fderiv ℝ P x0).toLinearMap =
        (LinearMap.det (fderiv ℝ C capValue).toLinearMap *
          (epsilon * (b * deriv g theta))) *
          LinearMap.det (fderiv ℝ transition y).toLinearMap := by
      rw [hchain.fderiv]
      change epsilon * LinearMap.det
        ((fderiv ℝ C capValue).toLinearMap.comp
          ((fderiv ℝ transition y).toLinearMap.comp L.toLinearMap)) = _
      rw [LinearMap.det_comp, LinearMap.det_comp, hdetD]
      ring
    rw [hdetIdentity] at hpositiveP
    have hfactor := mul_pos hposC hclockPositive
    by_contra hn
    have hle : LinearMap.det (fderiv ℝ transition y).toLinearMap ≤ 0 := le_of_not_gt hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hfactor.le hle
    exact (not_lt_of_ge hm) hpositiveP

end KnotHolonomy.ProofExecution20261021.Task0304ControlledSeamFamily
