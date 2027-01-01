import P026NativeModelBundle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open P026Connection
universe u v
variable {X : Type u} [TopologicalSpace X]
  (A : NativeAtlasData X) (L : NativeAtlasLaws A)
  (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)]
  (e : (i : A.Chart) → F i ≃ₗᵢ[ℝ] AdjointModel)
  (rho : (i : A.Chart) → ZMod (A.order i) → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
  (rho_zero : ∀ i a, rho i 0 a = a)
  (rho_add : ∀ i g h a, rho i (g+h) a = rho i g (rho i h a))
  (rho_bracket : ∀ i g a b, rho i g (nativeBracket a b) = nativeBracket (rho i g a) (rho i g b))
  (M : NativeModelBundle A L rho)

private theorem coordinate_bracket {V W : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ev : V ≃ₗᵢ[ℝ] AdjointModel) (ew : W ≃ₗᵢ[ℝ] AdjointModel)
    (f : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hf : ∀ a b, f (nativeBracket a b) = nativeBracket (f a) (f b)) (a b : V) :
    coordinateIsometry ev ew f (pullNativeBracket ev a b) =
      pullNativeBracket ew (coordinateIsometry ev ew f a) (coordinateIsometry ev ew f b) := by
  apply ew.injective
  simp only [coordinateIsometry_apply, pullNativeBracket_read, LinearIsometryEquiv.apply_symm_apply]
  exact hf _ _

/-- All geometric data stay in the specified literal fibres; coordinates only
conjugate the already constructed model maps. -/
def NativeModelBundle.coordinateData : NativeAdjointData A F where
  finiteDimensional := fun _ => inferInstance
  dimension := fun i => (e i).toLinearEquiv.finrank_eq.trans native_rank_three
  bracket := fun i => pullNativeBracket (e i)
  bracket_skew := fun i => pullNativeBracket_skew (e i)
  bracket_jacobi := fun i => pullNativeBracket_jacobi (e i)
  deck := fun i g => (coordinateIsometry (e i) (e i) (rho i g)).toContinuousLinearEquiv
  deck_zero := by
    intro i a
    change (e i).symm (rho i 0 (e i a)) = a
    rw [rho_zero, LinearIsometryEquiv.symm_apply_apply]
  deck_add := by
    intro i g h a
    change (e i).symm (rho i (g+h) (e i a)) =
      (e i).symm (rho i g (e i ((e i).symm (rho i h (e i a)))))
    rw [LinearIsometryEquiv.apply_symm_apply, rho_add]
  deck_inner := fun i g => (coordinateIsometry (e i) (e i) (rho i g)).inner_map_map
  deck_bracket := fun i g => coordinate_bracket (e i) (e i) (rho i g) (rho_bracket i g)
  orientationForm := fun i => pullNativeOrientation (e i)
  orientation_nonzero := fun i => pullNativeOrientation_nonzero (e i)
  deck_orientation := fun i g => pullNativeOrientation_preserved (e i)
    (coordinateIsometry (e i) (e i) (rho i g))
    (coordinate_bracket (e i) (e i) (rho i g) (rho_bracket i g))
  transition := fun a z => (coordinateIsometry (e (A.sourceChart a)) (e (A.targetChart a))
    (M.transition a z)).toContinuousLinearEquiv
  transition_smooth := fun a =>
    (coordinateOperator (e (A.sourceChart a)) (e (A.targetChart a))).contDiff.comp_contDiffOn (M.smooth a)
  transition_inner := fun a z _hz =>
    (coordinateIsometry (e (A.sourceChart a)) (e (A.targetChart a)) (M.transition a z)).inner_map_map
  transition_bracket := fun a z hz => coordinate_bracket
    (e (A.sourceChart a)) (e (A.targetChart a)) (M.transition a z) (M.bracket a z hz)

namespace NativeModelBundle
variable {A L F e rho rho_zero rho_add rho_bracket M}

theorem coordinateData_transition_read (a : A.Arrow) (z : A.Model) (v : F (A.sourceChart a)) :
    e (A.targetChart a)
      ((coordinateData A L F e rho rho_zero rho_add rho_bracket M).transition a z v) =
    M.transition a z (e (A.sourceChart a) v) :=
  (e (A.targetChart a)).apply_symm_apply _

theorem coordinateData_deck_read (i : A.Chart) (g : ZMod (A.order i)) (v : F i) :
    e i ((coordinateData A L F e rho rho_zero rho_add rho_bracket M).deck i g v) =
    rho i g (e i v) := (e i).apply_symm_apply _

theorem coordinate_cast {i j : A.Chart} (h : i = j) (v : F i) :
    e j (nativeFibreCast F h v) = e i v := by cases h; rfl

def coordinateLaws : NativeAdjointLaws A L F
    (coordinateData A L F e rho rho_zero rho_add rho_bracket M) where
  identity := by
    intro i z hz v
    apply (e (A.targetChart (L.identity i))).injective
    rw [coordinateData_transition_read, coordinate_cast, coordinate_cast, M.identity i z hz]
    rfl
  inverse := by
    intro a z hz v
    apply (e (A.targetChart (L.inverse a))).injective
    rw [coordinateData_transition_read, coordinate_cast, coordinateData_transition_read,
      coordinate_cast, M.inverse a z hz]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  compose := by
    intro a b h z hz hb v
    apply (e (A.targetChart (L.compose a b h))).injective
    rw [coordinateData_transition_read, coordinate_cast, coordinate_cast,
      coordinateData_transition_read, coordinate_cast, coordinateData_transition_read, M.compose a b h z hz hb]
    rfl
  deck := by
    intro i g z hz v
    apply (e (A.targetChart (L.deckArrow i g))).injective
    rw [coordinateData_transition_read, coordinate_cast, coordinate_cast,
      coordinateData_deck_read, M.deck i g z hz]
  orientation := by
    intro a z hz v
    change nativeOrientation (fun j => e (A.targetChart a)
      ((coordinateData A L F e rho rho_zero rho_add rho_bracket M).transition a z (v j))) =
      nativeOrientation (fun j => e (A.sourceChart a) (v j))
    simp only [coordinateData_transition_read]
    exact nativeOrientation_isometry_bracket _ (M.bracket a z hz) _

end NativeModelBundle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
