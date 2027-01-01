import ProjectionMove

noncomputable section

set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

namespace Knot036.Recolour

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open scoped Topology

universe u v

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V W : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℝ (W i)]

/-- A constant change of colour commutes with the unweighted projected first
covariant jet at a point where both colour connections vanish. -/
theorem project_colour
    (e : ∀ i, V i ≃ₗᵢ[ℝ] W i)
    (C : LocalConnectionCoefficients A V) (C' : LocalConnectionCoefficients A W)
    (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (H' : NativeHodgeTwoData A W)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (s : A.Model → NativeOrdered A.dimension 1 (V i))
    (s' : A.Model → NativeOrdered A.dimension 1 (W i))
    (hs : DifferentiableAt ℝ s z) (_hs' : DifferentiableAt ℝ s' z)
    (he : ∀ᶠ y in 𝓝 z, ∀ a, s' y a = e i (s y a))
    (hΓ : ∀ v w, C'.christoffel i z v w = C.christoffel i z v w)
    (h0 : ∀ v a, C.coefficient i z v a = 0)
    (h0' : ∀ v a, C'.coefficient i z v a = 0)
    (hstar : Knot036.Cutoff.StarCopy H' i z H i z
      (ContinuousLinearEquiv.refl ℝ A.Model) (e i)) :
    (Knot036.Cutoff.project g H' i z (orderedCovariantTensor C' i s' z)).1 =
      e i (Knot036.Cutoff.project g H i z (orderedCovariantTensor C i s z)).1 ∧
    ∀ a, (Knot036.Cutoff.project g H' i z (orderedCovariantTensor C' i s' z)).2 a =
      e i ((Knot036.Cutoff.project g H i z (orderedCovariantTensor C i s z)).2 a) := by
  let P : NativeOrdered A.dimension 1 (V i) →L[ℝ] NativeOrdered A.dimension 1 (W i) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 1 => A.Model)
      (V i) (W i) (e i).toContinuousLinearEquiv.toContinuousLinearMap
  have hP (T : NativeOrdered A.dimension 1 (V i)) (a : Fin 1 → A.Model) :
      P T a = e i (T a) := rfl
  have hGerm : s' =ᶠ[𝓝 z] (fun y => P (s y)) := by
    filter_upwards [he] with y hy
    apply ContinuousMultilinearMap.ext
    intro a
    exact (hy a).trans (hP (s y) a).symm
  have hDeriv : fderiv ℝ s' z = P.comp (fderiv ℝ s z) :=
    (hGerm.fderiv_eq (𝕜 := ℝ)).trans (P.hasFDerivAt.comp z hs.hasFDerivAt).fderiv
  have hValue : ∀ a, s' z a = e i (s z a) := he.self_of_nhds
  have hRead (a : Fin 2 → A.Model) :
      orderedCovariantTensor C' i s' z a = e i (orderedCovariantTensor C i s z a) := by
    simp only [orderedCovariantTensor_apply, tangentSlotDifferential_apply, Fin.sum_univ_one,
      h0, h0', add_zero, hΓ, hValue, hDeriv, ContinuousLinearMap.comp_apply, hP, map_sub]
  have hProject := Knot036.Cutoff.projection_copy g H' i z g H i z
    (ContinuousLinearEquiv.refl ℝ A.Model) (e i) hz hz (Equiv.refl (Fin A.dimension))
    (fun _ _ => rfl) hstar (orderedCovariantTensor C' i s' z)
    (orderedCovariantTensor C i s z) (fun v w => hRead ![v,w])
  refine ⟨congrArg Prod.fst hProject, ?_⟩
  intro a
  exact congrArg (fun p : W i × NativeAlternating A.dimension 2 (W i) => p.2 a) hProject

#print axioms project_colour

end Knot036.Recolour

end
