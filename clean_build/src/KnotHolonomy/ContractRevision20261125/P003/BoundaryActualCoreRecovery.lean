import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCore
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01RegularRecovery

/-! Recovery on the original knot complement from the exact actual-S I01
carrier. The recovered covector uses the genuine native chart derivative,
including its tangent-space identifications. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreRecovery
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace
open BoundaryI01Atlas BoundaryI01Regular
open BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryActualAtlas BoundaryActualTransport BoundaryActualCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def chartForward (Y : Representative) (p : Complement Y)
    (z : TangentBundle (𝓡 3) (Complement Y)) : E3 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (regularChart Y p z.proj))
    (mfderiv (𝓡 3) 𝓘(ℝ,E3) (regularChart Y p) z.proj z.2)

theorem chartForward_inverse (Y : Representative) (p : Complement Y)
    (x w : E3) (hx : x ∈ (regularChart Y p).target) :
    chartForward Y p (tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart Y p).symm
      (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
        TangentBundle 𝓘(ℝ,E3) E3)) = w := by
  let e := regularChart Y p
  have hp : e.symm x ∈ e.source := e.map_target hx
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ,E3) e (e.symm x) :=
    ((regularChartPartial Y p).contMDiffOn_toFun.contMDiffAt
      (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ,E3) (𝓡 3) e.symm x :=
    ((regularChartPartial Y p).contMDiffOn_invFun.contMDiffAt
      (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  let z : TangentBundle 𝓘(ℝ,E3) E3 :=
    ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩
  have h := tangentMapWithin_congr (I := 𝓘(ℝ,E3)) (I' := 𝓘(ℝ,E3))
    (s := e.target) (f := e ∘ e.symm) (f₁ := id)
    (fun y hy => e.right_inv hy) z hx
  have hc : tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) (e ∘ e.symm) z =
      tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) (id : E3 → E3) z := by
    simpa only [tangentMapWithin,tangentMap,z,
      mfderivWithin_of_isOpen e.open_target hx] using h
  rw [tangentMap_id] at hc
  rw [tangentMap_comp_at z hf hg] at hc
  have he := congrArg (fun v : TangentBundle 𝓘(ℝ,E3) E3 =>
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) v.proj) v.2) hc
  simpa only [chartForward,tangentMap,z,e,id_eq,ContinuousLinearEquiv.apply_symm_apply] using he

theorem nativeChart_tangent_inverse_at (Y : Representative) (p q : Complement Y)
    (hq : q ∈ (regularChart Y p).source) (v : TangentSpace (𝓡 3) q) :
    tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart Y p).symm
      (tangentMap (𝓡 3) 𝓘(ℝ,E3) (regularChart Y p)
        (⟨q,v⟩ : TangentBundle (𝓡 3) (Complement Y))) = ⟨q,v⟩ := by
  let e := regularChart Y p
  have ht : e q ∈ e.target := e.map_source hq
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ,E3) e q :=
    ((regularChartPartial Y p).contMDiffOn_toFun.contMDiffAt
      (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ,E3) (𝓡 3) e.symm (e q) :=
    ((regularChartPartial Y p).contMDiffOn_invFun.contMDiffAt
      (e.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  let z : TangentBundle (𝓡 3) (Complement Y) := ⟨q,v⟩
  have h := tangentMapWithin_congr (I := (𝓡 3)) (I' := (𝓡 3))
    (s := e.source) (f := e.symm ∘ e) (f₁ := id)
    (fun y hy => e.left_inv hy) z hq
  have hc : tangentMap (𝓡 3) (𝓡 3) (e.symm ∘ e) z =
      tangentMap (𝓡 3) (𝓡 3) (id : Complement Y → Complement Y) z := by
    simpa only [tangentMapWithin,tangentMap,z,
      mfderivWithin_of_isOpen e.open_source hq] using h
  rw [tangentMap_id] at hc
  rw [tangentMap_comp_at z hg hf] at hc
  exact hc

variable {S : ASDSetup.Raw.{u} d n omega} {hS : S.GeometryConditions} {side : Bool}

def physicalScalar (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) : HilbertSU2 :=
  (u.val (.inr p) (regularChart _ p p)).1

def physicalCovector (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2 :=
  (u.val (.inr p) (regularChart _ p p)).2.comp
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (regularChart _ p p)).toContinuousLinearMap.comp
      (mfderiv (𝓡 3) 𝓘(ℝ,E3) (regularChart _ p) p))

theorem regular_center_lift (p : Complement (ASDGeometry.endKnot (K := K) side))
    (x : E3) (hx : x ∈ (regularChart _ p).target) :
    let q := (regularChart _ p).symm x
    x ∈ (arrow S hS side (.regular p q)).domain ∧
      (arrow S hS side (.regular p q)).toFun x = regularChart _ q q := by
  let q := (regularChart _ p).symm x
  have hq : q ∈ (regularChart _ q).source := mem_chart_source E3 q
  apply regular_lift S hS side p q x (regularChart _ q q) hx
    ((regularChart _ q).map_source hq)
  change q.val = ((regularChart _ q).symm (regularChart _ q q)).val
  rw [(regularChart _ q).left_inv hq]

theorem regular_scalar_matching (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x : E3)
    (hx : x ∈ (regularChart _ p).target) :
    physicalScalar u ((regularChart _ p).symm x) = (u.val (.inr p) x).1 := by
  obtain ⟨ha,he⟩ := regular_center_lift (S := S) (hS := hS) p x hx
  have h := BoundaryActualCore.overlap_scalar u
    (.regular p ((regularChart _ p).symm x)) x ha
  change (u.val (.inr ((regularChart _ p).symm x))
    ((arrow S hS side (.regular p ((regularChart _ p).symm x))).toFun x)).1 =
      (u.val (.inr p) x).1 at h
  rw [he] at h
  exact h

theorem regular_covector_matching (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x w : E3)
    (hx : x ∈ (regularChart _ p).target) :
    physicalCovector u ((regularChart _ p).symm x)
      (mfderiv 𝓘(ℝ,E3) (𝓡 3) (regularChart _ p).symm x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) =
      (u.val (.inr p) x).2 w := by
  let q := (regularChart _ p).symm x
  let a := arrow S hS side (.regular p q)
  obtain ⟨ha,he⟩ := regular_center_lift (S := S) (hS := hS) p x hx
  have ht := congrArg (chartForward (ASDGeometry.endKnot (K := K) side) q)
    (regularArrow_tangentMap a p q rfl rfl ha w)
  rw [he] at ht
  rw [chartForward_inverse _ q _ _
    ((regularChart _ q).map_source (mem_chart_source E3 q))] at ht
  have h := BoundaryActualCore.overlap_covector u (.regular p q) x w ha
  change (u.val (.inr q) (a.toFun x)).2 (arrowDerivative a x w) =
    (u.val (.inr p) x).2 w at h
  rw [he,ht] at h
  exact h

theorem physical_scalar_eq_chart (u : Core S hS side)
    (p q : Complement (ASDGeometry.endKnot (K := K) side))
    (hq : q ∈ (regularChart _ p).source) :
    physicalScalar u q = (u.val (.inr p) (regularChart _ p q)).1 := by
  have h := regular_scalar_matching u p (regularChart _ p q)
    ((regularChart _ p).map_source hq)
  rwa [(regularChart _ p).left_inv hq] at h

theorem physical_covector_eq_chart (u : Core S hS side)
    (p q : Complement (ASDGeometry.endKnot (K := K) side))
    (hq : q ∈ (regularChart _ p).source) (v : TangentSpace (𝓡 3) q) :
    physicalCovector u q v = (u.val (.inr p) (regularChart _ p q)).2
      (chartForward _ p (⟨q,v⟩ : TangentBundle (𝓡 3)
        (Complement (ASDGeometry.endKnot (K := K) side)))) := by
  have h := regular_covector_matching u p (regularChart _ p q)
    (chartForward _ p (⟨q,v⟩ : TangentBundle (𝓡 3)
      (Complement (ASDGeometry.endKnot (K := K) side))))
    ((regularChart _ p).map_source hq)
  have ht := congrArg (fun z : TangentBundle (𝓡 3)
      (Complement (ASDGeometry.endKnot (K := K) side)) => physicalCovector u z.proj z.2)
    (nativeChart_tangent_inverse_at _ p q hq v)
  have he : physicalCovector u ((regularChart _ p).symm (regularChart _ p q))
      (mfderiv 𝓘(ℝ,E3) (𝓡 3) (regularChart _ p).symm (regularChart _ p q)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (regularChart _ p q)).symm
          (chartForward _ p (⟨q,v⟩ : TangentBundle (𝓡 3)
            (Complement (ASDGeometry.endKnot (K := K) side)))))) =
      physicalCovector u q v := by
    simpa only [chartForward,tangentMap,ContinuousLinearEquiv.symm_apply_apply] using ht
  exact he.symm.trans h

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreRecovery
