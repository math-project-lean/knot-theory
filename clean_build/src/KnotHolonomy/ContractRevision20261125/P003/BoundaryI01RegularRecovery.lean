import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Regular

/-!
Recovery of the original smooth scalar and native covector from the actual
retained-chart coefficient family. In particular, its linear family map is
injective on the same full-chart boundary core.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryI01RegularRecovery
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open GaugeGeometry SingularAnalysis SU2HilbertTrace FixedCone
open BoundaryI01Atlas BoundaryI01Regular

def regularForwardCoordinates (K : Representative) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) : E3 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (regularChart K p p))
    (mfderiv (𝓡 3) 𝓘(ℝ,E3) (regularChart K p) p v)

theorem nativeChart_tangent_inverse (K : Representative) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm
      (tangentMap (𝓡 3) 𝓘(ℝ,E3) (regularChart K p)
        (⟨p,v⟩ : TangentBundle (𝓡 3) (Complement K))) = ⟨p,v⟩ := by
  let e := regularChart K p
  have hp : p ∈ e.source := mem_chart_source E3 p
  have ht : e p ∈ e.target := e.map_source hp
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ,E3) e p :=
    ((regularChartPartial K p).contMDiffOn_toFun.contMDiffAt
      (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ,E3) (𝓡 3) e.symm (e p) :=
    ((regularChartPartial K p).contMDiffOn_invFun.contMDiffAt
      (e.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  let z : TangentBundle (𝓡 3) (Complement K) := ⟨p,v⟩
  have h := tangentMapWithin_congr (I := (𝓡 3)) (I' := (𝓡 3))
    (s := e.source) (f := e.symm ∘ e) (f₁ := id)
    (fun q hq => e.left_inv hq) z hp
  have hc : tangentMap (𝓡 3) (𝓡 3) (e.symm ∘ e) z =
      tangentMap (𝓡 3) (𝓡 3) (id : Complement K → Complement K) z := by
    simpa only [tangentMapWithin, tangentMap, z,
      mfderivWithin_of_isOpen e.open_source hp] using h
  rw [tangentMap_id] at hc
  rw [tangentMap_comp_at z hg hf] at hc
  exact hc

theorem regularScalar_recover {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K) :
    regularScalar (K := K) (n := n) (ell := ell) u p (regularChart K p p) =
      (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).1 p := by
  unfold regularScalar
  rw [(regularChart K p).left_inv (mem_chart_source E3 p)]

theorem regularCovector_recover {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    regularCovector (K := K) (n := n) (ell := ell) u p (regularChart K p p)
        (regularForwardCoordinates K p v) =
      (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).2 p v := by
  have h := congrArg (fun z : TangentBundle (𝓡 3) (Complement K) =>
    (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).2 z.proj z.2)
      (nativeChart_tangent_inverse K p v)
  simpa only [regularCovector, regularForwardCoordinates, tangentMap,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

theorem regularFamilyMap_injective (K : Representative) (n ell : ℕ) :
    Function.Injective (regularFamilyMap K n ell) := by
  intro u v h
  have hc (p : Complement K) :
      regularCoefficients (K := K) (n := n) (ell := ell) u p (regularChart K p p) =
      regularCoefficients (K := K) (n := n) (ell := ell) v p (regularChart K p p) := by
    have hp : regularChart K p p ∈ (regularChart K p).target :=
      (regularChart K p).map_source (mem_chart_source E3 p)
    have he := congrFun (congrFun h p) (regularChart K p p)
    change regularFamily (K := K) (n := n) (ell := ell) u p (regularChart K p p) =
      regularFamily (K := K) (n := n) (ell := ell) v p (regularChart K p p) at he
    rwa [regularFamily_eq (K := K) (n := n) (ell := ell) u p hp,
      regularFamily_eq (K := K) (n := n) (ell := ell) v p hp] at he
  apply BoundaryFullCore.regular_injective K n ell
  apply Prod.ext
  · apply ContMDiffSection.ext
    intro p
    have hs := congrArg Prod.fst (hc p)
    simpa only [regularCoefficients, regularScalar_recover] using hs
  · apply ContMDiffSection.ext
    intro p
    apply ContinuousLinearMap.ext
    intro w
    have hs := congrArg (fun z : Fiber => z.2 (regularForwardCoordinates K p w)) (hc p)
    simpa only [regularCoefficients, regularCovector_recover] using hs

end KnotHolonomy.ContractRevision20261125.P003.BoundaryI01RegularRecovery
