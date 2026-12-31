import KnotHolonomy.ProofExecution20261021.Task0304NativeSublevelPositiveOverlap
import KnotHolonomy.ProofExecution20261021.Task0304ControlledPhysicalChartSmoothTransport
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Set Function Filter Manifold IsManifold
open scoped Manifold ContDiff _root_.Topology

noncomputable section

universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304CapFamilyCoherence

open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus
open KnotHolonomy.Unknotting.SphereChart (E4)
open Task0304ControlledPhysicalChartSmoothTransport

-- Reuse the admitted private theorem through ordinary theorem elaboration.
-- No private proof BODY is copied and no maximality hypothesis is introduced.
run_cmd do
  let env ← Lean.getEnv
  let owner := `KnotHolonomy.ProofExecution20261021.Task0304ControlledPhysicalChartSmoothTransport
  let user := `KnotHolonomy.ProofExecution20261021.Task0304ControlledPhysicalChartSmoothTransport.good_physical_chart_mem_maximalAtlas
  let ownerIdx ← (env.getModuleIdx? owner).getDM
    (throwError "M142 cap coherence: original defining module is absent")
  let actualImport ← (env.header.modules[ownerIdx.toNat]?).getDM
    (throwError "M142 cap coherence: original module index is out of range")
  unless actualImport.module == owner do
    throwError "M142 cap coherence: original module/index disagreement"
  let matching : Array Lean.ConstantInfo := env.toKernelEnv.constants.fold
    (fun acc n ci =>
      if env.getModuleIdxFor? n == some ownerIdx && Lean.privateToUserName n == user then
        acc.push ci
      else acc) #[]
  unless matching.size == 1 do
    throwError "M142 cap coherence: expected one original maximality theorem; found {matching.size}"
  let ci ← (matching[0]?).getDM
    (throwError "M142 cap coherence: original maximality theorem disappeared")
  unless Lean.isPrivateName ci.name do
    throwError "M142 cap coherence: selected theorem is not private"
  match ci with
  | .thmInfo _ => pure ()
  | _ => throwError "M142 cap coherence: selected declaration is not a theorem"
  unless ci.levelParams == [`u] do
    throwError "M142 cap coherence: original theorem levels differ: {reprStr ci.levelParams}"
  Lean.logInfo m!"M142_CAP_MAX_REUSE owner={owner.toString} user={user.toString} kernel={ci.name.toString} levels={reprStr ci.levelParams}"
  let oldId := Lean.mkCIdent ci.name
  let newId := Lean.mkIdent `existing_good_physical_chart_mem_maximalAtlas
  let aliasType ← `(term|
    ∀ {Sigma : Type*} [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
      (i : Sigma → E4)
      (hAtlas : ∀ d ∈ atlas Plane Sigma, ∀ q ∈ d.target,
        ContDiffAt ℝ ∞ (fun z : Plane => i (d.symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) q))
      (c : OpenPartialHomeomorph Sigma Plane)
      (hc : ∀ q ∈ c.target,
        ContDiffAt ℝ ∞ (fun z : Plane => i (c.symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i (c.symm z)) q)),
      c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma)
  Lean.Elab.Command.elabCommand (← `(command|
    private theorem $newId:ident : $aliasType:term := by
      exact @$oldId:ident))

private theorem native_overlap_source_nhds
    (S : CompactOrientedSurface.{v})
    (Ei Ej : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hEi : Ei ∈ S.core.orientation.charts)
    (p : SurfaceInterior S.core.carrier)
    (hpi : p.val ∈ Ei.source) (hpj : p.val ∈ Ej.source) :
    (boundaryModel.extendCoordChange Ei Ej).source ∈
      𝓝 (Ei.extend boundaryModel p.val) := by
  have hEmax := S.core.orientation.smooth hEi
  let Phi : PartialDiffeomorph boundaryModel boundaryModel
      S.core.carrier HalfPlane ∞ :=
    { toPartialEquiv := Ei.toPartialEquiv
      open_source := Ei.open_source
      open_target := Ei.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hEmax
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hEmax }
  have hlocal : IsLocalDiffeomorphAt boundaryModel boundaryModel ∞ Ei p.val :=
    ⟨Phi, hpi, fun _ _ => rfl⟩
  have hInterior : boundaryModel.IsInteriorPoint (Ei p.val) :=
    (hlocal.isInteriorPoint_iff (by simp)).mp p.property
  have hRange : range boundaryModel ∈ 𝓝 (Ei.extend boundaryModel p.val) := by
    change range boundaryModel ∈ 𝓝 (boundaryModel (Ei p.val))
    simpa only [extChartAt_self_apply] using
      (range_mem_nhds_isInteriorPoint hInterior)
  have hWithin := boundaryModel.extendCoordChange_source_mem_nhdsWithin'
    (e := Ei) (e' := Ej) hpi hpj
  simpa only [nhdsWithin_eq_nhds.mpr hRange] using hWithin

private theorem differentiable_of_det_pos (f : Plane → Plane) (x : Plane)
    (hpos : 0 < LinearMap.det (fderiv ℝ f x).toLinearMap) :
    DifferentiableAt ℝ f x := by
  by_contra hn
  rw [fderiv_zero_of_not_differentiableAt hn] at hpos
  simpa using hpos

private theorem common_reflection_matrix_det
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ) (hb : b = 1 ∨ b = -1) :
    Matrix.det (Matrix.diagonal ![1, b] * A * Matrix.diagonal ![1, b]) =
      Matrix.det A := by
  have hR : Matrix.det (Matrix.diagonal ![1, b]) = b := by
    simp [Matrix.det_fin_two]
  rw [Matrix.det_mul, Matrix.det_mul, hR]
  rcases hb with rfl | rfl <;> simp

/-- All ordered overlaps of actual positive cap charts on the SAME original surface are
positive. The supplied C_i/C_j positivity is the existing PNR conclusion; physical charts
and their ambient-good fields are the existing cap caller's outputs. Maximality is derived,
not assumed. The last clause records precisely the simultaneous common-reflection matrix
calculation; it does not assert a reflected OPH identity outside its actual domain. -/
theorem actual_positive_cap_chart_family_coherence
    (S : CompactOrientedSurface.{v})
    (K : Set E4) [ChartedSpace Plane (ULift.{u} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (hAtlas : ∀ d ∈ atlas Plane (ULift.{u} ↥K), ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (d.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (d.symm z).down.val) q))
    (i : S.core.carrier → E4) (hi : Injective i)
    (chi_i chi_j : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
    (Ei Ej : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hEi : Ei ∈ S.core.orientation.charts)
    (hEj : Ej ∈ S.core.orientation.charts)
    (hcontain_i : ∀ p ∈ chi_i.source, p.val ∈ Ei.source)
    (hcontain_j : ∀ p ∈ chi_j.source, p.val ∈ Ej.source)
    (hCi : ∀ x ∈ chi_i.target,
      0 < LinearMap.det (fderiv ℝ
        (fun z : Plane => Ei.extend boundaryModel (chi_i.symm z).val) x).toLinearMap)
    (hCj : ∀ x ∈ chi_j.target,
      0 < LinearMap.det (fderiv ℝ
        (fun z : Plane => Ej.extend boundaryModel (chi_j.symm z).val) x).toLinearMap)
    (cap_i cap_j : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (htarget_i : cap_i.target = chi_i.target)
    (htarget_j : cap_j.target = chi_j.target)
    (hinverse_i : ∀ x ∈ cap_i.target,
      (cap_i.symm x).down.val = i (chi_i.symm x).val)
    (hinverse_j : ∀ x ∈ cap_j.target,
      (cap_j.symm x).down.val = i (chi_j.symm x).val)
    (hgood_i : ∀ q ∈ cap_i.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (cap_i.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (cap_i.symm z).down.val) q))
    (hgood_j : ∀ q ∈ cap_j.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (cap_j.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (cap_j.symm z).down.val) q)) :
    cap_i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) ∧
    cap_j ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) ∧
    let T := cap_i.symm.trans cap_j
    let Ci : Plane → Plane := fun z => Ei.extend boundaryModel (chi_i.symm z).val
    let Cj : Plane → Plane := fun z => Ej.extend boundaryModel (chi_j.symm z).val
    let N := boundaryModel.extendCoordChange Ei Ej
    ∀ x ∈ T.source,
      (Cj ∘ T) =ᶠ[𝓝 x] (N ∘ Ci) ∧
      0 < LinearMap.det (fderiv ℝ T x).toLinearMap ∧
      (∀ (b : ℝ), b = 1 ∨ b = -1 →
        0 < Matrix.det
          (Matrix.diagonal ![1, b] *
            LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
              (fderiv ℝ T x).toLinearMap * Matrix.diagonal ![1, b])) := by
  have hmax_i := existing_good_physical_chart_mem_maximalAtlas
    (fun s : ULift.{u} ↥K => s.down.val) hAtlas cap_i hgood_i
  have hmax_j := existing_good_physical_chart_mem_maximalAtlas
    (fun s : ULift.{u} ↥K => s.down.val) hAtlas cap_j hgood_j
  refine ⟨hmax_i, hmax_j, ?_⟩
  dsimp only
  let T := cap_i.symm.trans cap_j
  let Ci : Plane → Plane := fun z => Ei.extend boundaryModel (chi_i.symm z).val
  let Cj : Plane → Plane := fun z => Ej.extend boundaryModel (chi_j.symm z).val
  let N := boundaryModel.extendCoordChange Ei Ej
  have hpoint : ∀ x ∈ T.source,
      (chi_i.symm x).val ∈ Ei.source ∧
      (chi_i.symm x).val ∈ Ej.source ∧ Cj (T x) = N (Ci x) := by
    intro x hx
    change x ∈ cap_i.target ∧ cap_i.symm x ∈ cap_j.source at hx
    have hyt : T x ∈ cap_j.target := cap_j.map_source hx.2
    have hxi : x ∈ chi_i.target := by
      rw [← htarget_i]
      exact hx.1
    have hyj : T x ∈ chi_j.target := by
      rw [← htarget_j]
      exact hyt
    have hSigma : cap_j.symm (T x) = cap_i.symm x := cap_j.left_inv hx.2
    have hsame : (chi_j.symm (T x)).val = (chi_i.symm x).val := by
      apply hi
      calc
        i (chi_j.symm (T x)).val = (cap_j.symm (T x)).down.val :=
          (hinverse_j (T x) hyt).symm
        _ = (cap_i.symm x).down.val :=
          congrArg (fun s : ULift.{u} ↥K => s.down.val) hSigma
        _ = i (chi_i.symm x).val := hinverse_i x hx.1
    have hpi := hcontain_i (chi_i.symm x) (chi_i.map_target hxi)
    have hpj : (chi_i.symm x).val ∈ Ej.source := by
      rw [← hsame]
      exact hcontain_j (chi_j.symm (T x)) (chi_j.map_target hyj)
    refine ⟨hpi, hpj, ?_⟩
    change Ej.extend boundaryModel (chi_j.symm (T x)).val =
      Ej.extend boundaryModel ((Ei.extend boundaryModel).symm
        (Ei.extend boundaryModel (chi_i.symm x).val))
    rw [hsame, Ei.extend_left_inv (I := boundaryModel) hpi]
  intro x hx
  have hxsource : x ∈ cap_i.target ∧ cap_i.symm x ∈ cap_j.source := hx
  have htx : T x ∈ cap_j.target := cap_j.map_source hxsource.2
  have hxi : x ∈ chi_i.target := by
    rw [← htarget_i]
    exact hxsource.1
  have htxj : T x ∈ chi_j.target := by
    rw [← htarget_j]
    exact htx
  obtain ⟨hpi, hpj, hval⟩ := hpoint x hx
  have heq : (Cj ∘ T) =ᶠ[𝓝 x] (N ∘ Ci) := by
    filter_upwards [T.open_source.mem_nhds hx] with z hz
    exact (hpoint z hz).2.2
  have hNhood : N.source ∈ 𝓝 (Ci x) :=
    native_overlap_source_nhds S Ei Ej hEi (chi_i.symm x) hpi hpj
  have hNativePos := S.core.orientation.positive Ei hEi Ej hEj
    (Ci x) (mem_of_mem_nhds hNhood)
  have hNpos : 0 < LinearMap.det (fderiv ℝ N (Ci x)).toLinearMap := by
    change 0 < LinearMap.det (fderivWithin ℝ N N.source (Ci x)).toLinearMap at hNativePos
    rw [fderivWithin_of_mem_nhds hNhood] at hNativePos
    exact hNativePos
  have hCiDiff := differentiable_of_det_pos Ci x (hCi x hxi)
  have hCjDiff := differentiable_of_det_pos Cj (T x) (hCj (T x) htxj)
  have hNDiff := differentiable_of_det_pos N (Ci x) hNpos
  have hTOn : ContMDiffOn (𝓡 2) (𝓡 2) ∞ T T.source :=
    contMDiffOn_of_mem_contDiffGroupoid (compatible_of_mem_maximalAtlas hmax_i hmax_j)
  have hTDiff : DifferentiableAt ℝ T x :=
    ((hTOn x hx).contMDiffAt (T.open_source.mem_nhds hx)).contDiffAt.differentiableAt (by simp)
  have hder : fderiv ℝ (Cj ∘ T) x = fderiv ℝ (N ∘ Ci) x := heq.fderiv_eq
  rw [fderiv_comp x hCjDiff hTDiff, fderiv_comp x hNDiff hCiDiff] at hder
  have hdet := congrArg (fun D : Plane →L[ℝ] Plane => LinearMap.det D.toLinearMap) hder
  change LinearMap.det
      ((fderiv ℝ Cj (T x)).toLinearMap.comp (fderiv ℝ T x).toLinearMap) =
    LinearMap.det
      ((fderiv ℝ N (Ci x)).toLinearMap.comp (fderiv ℝ Ci x).toLinearMap) at hdet
  simp only [LinearMap.det_comp] at hdet
  have hpositive : 0 < LinearMap.det (fderiv ℝ T x).toLinearMap := by
    have hm : 0 < LinearMap.det (fderiv ℝ Cj (T x)).toLinearMap *
        LinearMap.det (fderiv ℝ T x).toLinearMap := by
      rw [hdet]
      exact mul_pos hNpos (hCi x hxi)
    exact (mul_pos_iff_of_pos_left (hCj (T x) htxj)).mp hm
  refine ⟨heq, hpositive, ?_⟩
  intro b hb
  rw [common_reflection_matrix_det _ b hb, LinearMap.det_toMatrix]
  exact hpositive

end KnotHolonomy.ProofExecution20261021.Task0304CapFamilyCoherence
