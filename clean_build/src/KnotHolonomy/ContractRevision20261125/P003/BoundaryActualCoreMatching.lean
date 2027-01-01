import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreRecovery

/-! Exact physical scalar and covector readback of every full coefficient of
the actual-S I01 core. The colour change is the original end/atlas comparison
and the tangent pullback is the genuine derivative of the original cover. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreMatching
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open BoundaryI01Atlas BoundaryI01Regular
open BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryActualAtlas BoundaryActualCore BoundaryActualCoreRecovery BoundaryActualMixedColour

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem outward_points (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain) :
    (regularChart _ p).symm ((outward S hS side c p).toFun x) = physicalPoint S side c x := by
  apply Subtype.ext
  have h := (outward S hS side c p).projection x ha
  change ((regularChart _ p).symm ((outward S hS side c p).toFun x)).val =
    fullProjection (ASDGeometry.endKnot (K := K) side) n c x at h
  exact h.trans (physicalPoint_coe S hS side c hx).symm

theorem outward_tangentMap (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (x w : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain) :
    tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart _ p).symm
      (⟨(outward S hS side c p).toFun x,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((outward S hS side c p).toFun x)).symm
          (arrowDerivative (outward S hS side c p) x w)⟩ : TangentBundle 𝓘(ℝ,E3) E3) =
    tangentMap 𝓘(ℝ,E3) (𝓡 3) (physicalPoint S side c)
      (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
        TangentBundle 𝓘(ℝ,E3) E3) := by
  let a := outward S hS side c p
  let D := a.domain ∩ regularDomain S hS side c
  have hD : IsOpen D := a.domain_open.inter (regularDomain_open S hS side c)
  have hxd : x ∈ D := ⟨ha,hx⟩
  have hxp : a.toFun x ∈ (regularChart _ p).target := a.mapsTo ha
  have hpd : MDifferentiableAt 𝓘(ℝ,E3) (𝓡 3) (regularChart _ p).symm (a.toFun x) :=
    ((regularChartPartial _ p).contMDiffOn_invFun.contMDiffAt
      ((regularChart _ p).open_target.mem_nhds hxp)).mdifferentiableAt (by simp)
  have had : MDifferentiableAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun x :=
    (a.localDiffeomorph x ha).mdifferentiableAt (by simp)
  let z : TangentBundle 𝓘(ℝ,E3) E3 :=
    ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩
  have h := tangentMapWithin_congr (I := 𝓘(ℝ,E3)) (I' := (𝓡 3))
    (s := D) (f := (regularChart _ p).symm ∘ a.toFun) (f₁ := physicalPoint S side c)
    (fun y hy => outward_points S hS side c p y hy.2 hy.1) z hxd
  have ht : tangentMap 𝓘(ℝ,E3) (𝓡 3) ((regularChart _ p).symm ∘ a.toFun) z =
      tangentMap 𝓘(ℝ,E3) (𝓡 3) (physicalPoint S side c) z := by
    simpa only [tangentMapWithin,tangentMap,z,mfderivWithin_of_isOpen hD hxd] using h
  rw [tangentMap_comp_at z hpd had] at ht
  change tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart _ p).symm
      (tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun z) = _ at ht
  rw [show tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun z = _ from
    coordinateTangentMap_arrow a ha w] at ht
  exact ht

theorem outward_center (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c) :
    x ∈ (outward S hS side c (physicalPoint S side c x)).domain := by
  let p := physicalPoint S side c x
  have hp : p ∈ (regularChart _ p).source := mem_chart_source E3 p
  apply (outward_lift S hS side c p x (regularChart _ p p) hx.1
    ((regularChart _ p).map_source hp) ?_).1
  change fullProjection (ASDGeometry.endKnot (K := K) side) n c x =
    ((regularChart _ p).symm (regularChart _ p p)).val
  rw [(regularChart _ p).left_inv hp]
  exact (physicalPoint_coe S hS side c hx).symm

def physicalTangent (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (c : Circle)
    (x w : E3) : TangentSpace (𝓡 3) (physicalPoint S side c x) :=
  mfderiv 𝓘(ℝ,E3) (𝓡 3) (physicalPoint S side c) x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)

variable {S : ASDSetup.Raw.{u} d n omega} {hS : S.GeometryConditions} {side : Bool}

theorem full_scalar_matching (u : Core S hS side) (c : Circle) (x : E3)
    (hx : x ∈ regularDomain S hS side c) :
    (u.val (.inl c) x).1 = colour S hS side c x (physicalScalar u (physicalPoint S side c x)) := by
  let p := physicalPoint S side c x
  let a := outward S hS side c p
  have ha : x ∈ a.domain := outward_center S hS side c x hx
  have hs := regular_scalar_matching u p (a.toFun x) (a.mapsTo ha)
  rw [outward_points S hS side c p x hx ha] at hs
  have h := BoundaryActualCore.overlap_scalar u (.outward c p) x ha
  change (u.val (.inr p) (a.toFun x)).1 =
    (colour S hS side c x).symm (u.val (.inl c) x).1 at h
  have hc := congrArg (colour S hS side c x) (hs.trans h)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hc.symm

theorem full_covector_matching (u : Core S hS side) (c : Circle) (x w : E3)
    (hx : x ∈ regularDomain S hS side c) :
    (u.val (.inl c) x).2 w = colour S hS side c x
      (physicalCovector u (physicalPoint S side c x) (physicalTangent S side c x w)) := by
  let p := physicalPoint S side c x
  let a := outward S hS side c p
  have ha : x ∈ a.domain := outward_center S hS side c x hx
  have hs := regular_covector_matching u p (a.toFun x) (arrowDerivative a x w) (a.mapsTo ha)
  have ht := congrArg (fun z : TangentBundle (𝓡 3)
      (Complement (ASDGeometry.endKnot (K := K) side)) => physicalCovector u z.proj z.2)
    (outward_tangentMap S hS side c p x w hx ha)
  have he : physicalCovector u ((regularChart _ p).symm (a.toFun x))
      (mfderiv 𝓘(ℝ,E3) (𝓡 3) (regularChart _ p).symm (a.toFun x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (a.toFun x)).symm
          (arrowDerivative a x w))) =
      physicalCovector u (physicalPoint S side c x) (physicalTangent S side c x w) := ht
  have h := BoundaryActualCore.overlap_covector u (.outward c p) x w ha
  change (u.val (.inr p) (a.toFun x)).2 (arrowDerivative a x w) =
    (colour S hS side c x).symm ((u.val (.inl c) x).2 w) at h
  have hc := congrArg (colour S hS side c x) (he.symm.trans (hs.trans h))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hc.symm

#print axioms full_scalar_matching
#print axioms full_covector_matching

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreMatching
