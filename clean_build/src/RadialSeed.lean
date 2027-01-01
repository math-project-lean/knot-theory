import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Filter Topology
open scoped Topology ContDiff

namespace Knot036.Chart

abbrev Connection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Plane → Plane →L[ℝ] E →L[ℝ] E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialSeed (C : Connection E) (y x : Plane) : E →L[ℝ] E :=
  (-1 / 2 : ℝ) • C y (x - y) + (-1 / 4 : ℝ) • fderiv ℝ C y (x - y) (x - y)

theorem seed_zero (C : Connection E) (y : Plane) : radialSeed C y y = 0 := by
  simp [radialSeed]

theorem seed_smooth (C : Connection E) (y : Plane) : ContDiff ℝ ∞ (radialSeed C y) := by
  have hShift : ContDiff ℝ ∞ (fun x : Plane => x - y) := contDiff_id.sub contDiff_const
  have hFirst := (C y).contDiff.comp hShift
  have hSecond := ((fderiv ℝ C y).contDiff.comp hShift).clm_apply hShift
  exact (hFirst.const_smul (-1 / 2 : ℝ)).add (hSecond.const_smul (-1 / 4 : ℝ))

private theorem shifted_linear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Plane →L[ℝ] V) (y x : Plane) : HasFDerivAt (fun z => L (z - y)) L x := by
  have hShift : HasFDerivAt (fun z : Plane => z - y) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).sub_const y
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
    L.hasFDerivAt.comp x hShift

private theorem seed_deriv_read (C : Connection E) (y x v : Plane) :
    fderiv ℝ (radialSeed C y) x v = (-1 / 2 : ℝ) • C y v +
      (-1 / 4 : ℝ) • (fderiv ℝ C y (x - y) v + fderiv ℝ C y v (x - y)) := by
  let D := fderiv ℝ C y
  have hShift : HasFDerivAt (fun z : Plane => z - y) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).sub_const y
  have hLinear := shifted_linear (V:=Plane →L[ℝ] (E →L[ℝ] E)) D y x
  have hQuad := hLinear.clm_apply hShift
  have hDeriv := ((shifted_linear (C y) y x).const_smul (-1 / 2 : ℝ)).add
    (hQuad.const_smul (-1 / 4 : ℝ))
  change HasFDerivAt (radialSeed C y) _ x at hDeriv
  have hRead := congrArg (fun L : Plane →L[ℝ] (E →L[ℝ] E) => L v) hDeriv.fderiv
  simpa only [D, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
      using hRead

theorem seed_first (C : Connection E) (y v : Plane) :
    fderiv ℝ (radialSeed C y) y v = (-1 / 2 : ℝ) • C y v := by
  rw [seed_deriv_read]
  simp

theorem seed_second (C : Connection E) (y v w : Plane) :
    fderiv ℝ (fun z => fderiv ℝ (radialSeed C y) z w) y v =
      (-1 / 4 : ℝ) • (fderiv ℝ C y v w + fderiv ℝ C y w v) := by
  let D := fderiv ℝ C y
  let L : Plane →L[ℝ] (E →L[ℝ] E) := D.flip w + D w
  let c₀ : E →L[ℝ] E := (-1 / 2 : ℝ) • C y w
  have hFun : (fun z => fderiv ℝ (radialSeed C y) z w) =
      (fun z => c₀ + (-1 / 4 : ℝ) • L (z - y)) :=
    funext (fun z => seed_deriv_read C y z w)
  have hDeriv : HasFDerivAt (fun z => c₀ + (-1 / 4 : ℝ) • L (z - y)) ((-1 / 4 : ℝ) • L) y := by
    have hh := (hasFDerivAt_const c₀ y).add
      ((shifted_linear L y y).const_smul (-1 / 4 : ℝ))
    rw [zero_add] at hh
    exact hh
  rw [hFun, hDeriv.fderiv] <;> rfl

section Skew

variable [FiniteDimensional ℝ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem seed_skew (C : Connection E) (y : Plane)
    (h : ∀ᶠ x in 𝓝 y, ∀ u, (C x u).adjoint = -C x u)
    (hc : DifferentiableAt ℝ C y) (x : Plane) :
    (radialSeed C y x).adjoint = -radialSeed C y x := by
  let J : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.adjoint
  let adj := J.toContinuousLinearEquiv.toContinuousLinearMap
  have hAt : ∀ u, adj (C y u) = -C y u := mem_of_mem_nhds h
  have hJet (v w : Plane) : adj (fderiv ℝ C y v w) = -fderiv ℝ C y v w := by
    let evalW : (Plane →L[ℝ] (E →L[ℝ] E)) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.apply ℝ (E →L[ℝ] E) w
    let D := evalW.comp (fderiv ℝ C y)
    have hC := hc.hasFDerivAt
    have hEval : HasFDerivAt (fun z => C z w) D y := by
      have hh := hc.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
      convert hh using 1
      ext a b
      simp [D,evalW]
    have hAdj : HasFDerivAt (fun z => adj (C z w)) (adj.comp D) y :=
      by
        have hh := (adj.hasFDerivAt (x:=C y w)).comp y hEval
        exact hh
    have hGerm : (fun z => adj (C z w)) =ᶠ[𝓝 y] fun z => -C z w :=
      h.mono (fun z hz => hz w)
    have hEq : fderiv ℝ (fun z => adj (C z w)) y = fderiv ℝ (fun z => -C z w) y :=
      hGerm.fderiv_eq
    have hd := hAdj.fderiv.symm.trans (hEq.trans hEval.neg.fderiv)
    exact congrArg (fun L : Plane →L[ℝ] (E →L[ℝ] E) => L v) hd
  change adj (radialSeed C y x) = _
  simp only [radialSeed, map_add, map_smul, hAt, hJet, smul_neg, neg_add]

end Skew

#print axioms radialSeed
#print axioms seed_zero
#print axioms seed_smooth
#print axioms seed_skew
#print axioms seed_first
#print axioms seed_second

end Knot036.Chart
