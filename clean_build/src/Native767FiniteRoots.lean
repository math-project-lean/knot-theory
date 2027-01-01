import ActualOutgoingSignedFibres
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceActualCapNativeCoverTransition SourceFiniteFourier

theorem native767_rotation_iterate (c : ℂ) (j : ℕ) (z : E2) :
    (nativeNormalRotation c)^[j] z=nativeNormalRotation (c^j) z := by
  induction j with
  | zero => simp only [Function.iterate_zero,id_eq,pow_zero,nativeNormalRotation_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ]
    simp [nativeNormalRotation,KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM,mul_assoc,mul_comm]

theorem native767_finite_root_orbit (n : ℕ) (hn : 0<n) (z w : E2) (hz : z≠0)
    (eq : coverMap n w=coverMap n z) :
    ∃ j : Fin n,w=(nativeNormalRotation (deckRoot n))^[j.val] z := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c,hc,hw⟩ := (CompatibleCover.coverMap_fiber_iff n hz w).mp eq
  have hc' : (c:ℂ)^n=1 := by
    simpa only [Circle.coe_pow,Circle.coe_one] using congrArg (fun t : Circle => (t:ℂ)) hc
  obtain ⟨j,hj,he⟩ := (deckRoot_isPrimitiveRoot hn).eq_pow_of_pow_eq_one hc'
  refine ⟨⟨j,hj⟩,?_⟩
  rw [native767_rotation_iterate,he,hw]
  rfl
#print axioms native767_rotation_iterate
#print axioms native767_finite_root_orbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
