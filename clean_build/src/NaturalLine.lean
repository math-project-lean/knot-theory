import FirstProduct
noncomputable section
namespace Knot036.Cutoff
open Filter
open scoped Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def asLine : (E [×1]→L[ℝ] V) →L[ℝ] (E →L[ℝ] V) :=
  (continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap

theorem asLine_apply (t : E [×1]→L[ℝ] V) (v : E) : asLine t v = t ![v] := by
  change continuousMultilinearCurryFin1 ℝ E V t v = _
  rw [continuousMultilinearCurryFin1_apply]
  apply congrArg t
  funext j; fin_cases j; rfl

theorem read_derivative {s : E → E →L[ℝ] V} {t : F → F →L[ℝ] W}
    {φ : E → F} {T : E → V →L[ℝ] W} {k : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x)
    (hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x)
    (hT : DifferentiableAt ℝ T x) (hk : DifferentiableAt ℝ k x)
    (hs : DifferentiableAt ℝ s x) (ht : DifferentiableAt ℝ t (φ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ v, T y (s y v) = k y • t (φ y) (fderiv ℝ φ y v))
    (w v : E) :
    T x (fderiv ℝ s x w v) + fderiv ℝ T x w (s x v) =
      k x • (t (φ x) (fderiv ℝ (fderiv ℝ φ) x w v) +
        fderiv ℝ t (φ x) (fderiv ℝ φ x w) (fderiv ℝ φ x v)) +
         fderiv ℝ k x w • t (φ x) (fderiv ℝ φ x v) := by
  let ev : (E →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  let atv : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have ha := hT.hasFDerivAt.clm_apply (ev.hasFDerivAt.comp x hs.hasFDerivAt)
  have hb := hk.hasFDerivAt.smul ((ht.hasFDerivAt.comp x hφ.hasFDerivAt).clm_apply
    (atv.hasFDerivAt.comp x hφ'.hasFDerivAt))
  have hx := ha.unique (hb.congr_of_eventuallyEq (he.mono fun _ h => h v))
  exact congrArg (fun r : E →L[ℝ] W => r w) hx

theorem read_connection {s : E → E →L[ℝ] V} {t : F → F →L[ℝ] W}
    {φ : E → F} {T : E → V →L[ℝ] W} {k : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x)
    (hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x)
    (hT : DifferentiableAt ℝ T x) (hk : DifferentiableAt ℝ k x)
    (hs : DifferentiableAt ℝ s x) (ht : DifferentiableAt ℝ t (φ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ v, T y (s y v) = k y • t (φ y) (fderiv ℝ φ y v))
    (A : E →L[ℝ] V →L[ℝ] V) (B : F →L[ℝ] W →L[ℝ] W)
    (Γ : E →L[ℝ] E →L[ℝ] E) (Δ : F →L[ℝ] F →L[ℝ] F)
    (hcol : ∀ w u, T x (A w u) = fderiv ℝ T x w u + B (fderiv ℝ φ x w) (T x u))
    (hmet : ∀ w u, fderiv ℝ φ x (Γ w u) =
      fderiv ℝ (fderiv ℝ φ) x w u + Δ (fderiv ℝ φ x w) (fderiv ℝ φ x u))
    (w v : E) :
    T x (fderiv ℝ s x w v + A w (s x v) - s x (Γ w v)) =
       k x • (fderiv ℝ t (φ x) (fderiv ℝ φ x w) (fderiv ℝ φ x v) +
         B (fderiv ℝ φ x w) (t (φ x) (fderiv ℝ φ x v)) -
         t (φ x) (Δ (fderiv ℝ φ x w) (fderiv ℝ φ x v))) +
       fderiv ℝ k x w • t (φ x) (fderiv ℝ φ x v) := by
  have h0 := he.self_of_nhds
  rw [map_sub,map_add,hcol,← add_assoc,read_derivative hφ hφ' hT hk hs ht he w v,
      h0 v,h0 (Γ w v),hmet w v,map_add,map_smul]
  simp only [smul_add,smul_sub]
  abel

open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {Y : A.Chart → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]

theorem covariant_asLine (C : LocalConnectionCoefficients A Y) (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension 1 (Y i)) (x : A.Model)
    (hs : DifferentiableAt ℝ s x) (w v : A.Model) :
    orderedCovariantTensor C i s x ![w,v] =
      fderiv ℝ (fun z => asLine (s z)) x w v +
       C.coefficient i x w (asLine (s x) v) - asLine (s x) (C.christoffel i x w v) := by
  let ev : NativeOrdered A.dimension 1 (Y i) →L[ℝ] A.Model →L[ℝ] (Y i) := asLine
  have hh : fderiv ℝ (fun z => asLine (s z)) x = ev.comp (fderiv ℝ s x) :=
    (ev.hasFDerivAt.comp x hs.hasFDerivAt).fderiv
  rw [hh,orderedCovariantTensor_apply,tangentSlotDifferential_apply,Fin.sum_univ_one]
  have hq : Fin.tail (![w,v] : Fin 2 → A.Model) = ![v] := by funext j; fin_cases j; rfl
  rw [hq]
  change fderiv ℝ s x w ![v] + C.coefficient i x w (s x ![v]) -
      s x (Function.update ![v] 0 (C.christoffel i x w v)) =
      asLine (fderiv ℝ s x w) v + C.coefficient i x w (asLine (s x) v) -
      asLine (s x) (C.christoffel i x w v)
  have hu (z : A.Model) : Function.update ![v] 0 z = ![z] := by
    funext j; fin_cases j; exact Function.update_self _ _ _
  rw [hu,asLine_apply,asLine_apply,asLine_apply]

#print axioms asLine
#print axioms asLine_apply
#print axioms read_derivative
#print axioms read_connection
#print axioms covariant_asLine
end Knot036.Cutoff
end
