import I07OriginalCoverJetBridge

/-! Exact dependency boundary for the accepted I06 interface. These lemmas
keep A, V, B, H, g and D fixed and inspect only the independent connection
argument. They are not an original-S calibration and make no adoption claim. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameAtlasConnectionDependence
open NativeFiniteJets I07NativeCovariantCoefficients I07OriginalCoverJetBridge
universe u v
variable {M : Type u} [TopologicalSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

/-- Add a literal zeroth-order colour-connection term. The chart, fibres and
Christoffel map do not change. -/
def addColour (C : LocalConnectionCoefficients A V)
    (K : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i) :
    LocalConnectionCoefficients A V where
  coefficient i x := C.coefficient i x + K i x
  christoffel := C.christoffel

theorem addColour_covariant_apply (C : LocalConnectionCoefficients A V)
    (K : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
    (i : A.Chart) {p : ℕ} (T : A.Model → NativeOrdered A.dimension p (V i))
    (x : A.Model) (w : Fin (p+1) → A.Model) :
    orderedCovariantTensor (addColour C K) i T x w =
      orderedCovariantTensor C i T x w + K i x (w 0) (T x (Fin.tail w)) := by
  rw [nativeCovariantTensor_eq_rawJet, nativeCovariantTensor_eq_rawJet,
    rawJet_apply, rawJet_apply]
  simp only [addColour, add_apply]
  abel

/-- The same I06 record accepts both independent connection arguments. A
nonzero colour action gives different covariant tensors at the very same
point and on the same field. -/
theorem addColour_covariant_ne (C : LocalConnectionCoefficients A V)
    (K : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
    (i : A.Chart) {p : ℕ} (T : A.Model → NativeOrdered A.dimension p (V i))
    (x : A.Model) (w : Fin (p+1) → A.Model)
    (hK : K i x (w 0) (T x (Fin.tail w)) ≠ 0) :
    orderedCovariantTensor (addColour C K) i T x ≠
      orderedCovariantTensor C i T x := by
  intro h
  have e := congrArg (fun Z : NativeOrdered A.dimension (p+1) (V i) => Z w) h
  rw [addColour_covariant_apply] at e
  exact hK (add_left_cancel (e.trans (add_zero _).symm))

/-- A concrete colour term, using an unchanged coordinate covector and the
identity of each already supplied colour fibre. -/
def coordinateColourShift (j : Fin A.dimension) :
    ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i :=
  fun i _ => (coordinateCovector j).smulRight (ContinuousLinearMap.id ℝ (V i))

theorem coordinateColourShift_apply (j : Fin A.dimension) (i : A.Chart)
    (x v : A.Model) (t : V i) :
    coordinateColourShift (V := V) j i x v t = (v j) • t := by
  simp [coordinateColourShift]

theorem concrete_same_carrier_connection_change (C : LocalConnectionCoefficients A V)
    (i : A.Chart) (j : Fin A.dimension) (x : A.Model) (t : V i) (ht : t ≠ 0) :
    let T : A.Model → NativeOrdered A.dimension 0 (V i) :=
      fun _ => scalarTensor (t, 0)
    ∃ C' : LocalConnectionCoefficients A V,
      C'.christoffel = C.christoffel ∧
      orderedCovariantTensor C' i T x ≠ orderedCovariantTensor C i T x := by
  intro T
  refine ⟨addColour C (coordinateColourShift j), rfl, ?_⟩
  apply addColour_covariant_ne C (coordinateColourShift j) i T x
    (fun _ => EuclideanSpace.single j 1)
  simpa [coordinateColourShift_apply, T] using ht

/-- Restricting to an open common chart cannot change the derivative of a
field whose germ is unchanged. All connection terms are retained. -/
theorem covariantTensor_congr_germ (C : LocalConnectionCoefficients A V)
    (i : A.Chart) {p : ℕ} {T U : A.Model → NativeOrdered A.dimension p (V i)}
    {x : A.Model} (h : T =ᶠ[nhds x] U) :
    orderedCovariantTensor C i T x = orderedCovariantTensor C i U x := by
  ext w
  rw [nativeCovariantTensor_eq_rawJet, nativeCovariantTensor_eq_rawJet,
    rawJet_apply, rawJet_apply, h.fderiv_eq, h.self_of_nhds]

theorem covariantTensor_congr_on_open (C : LocalConnectionCoefficients A V)
    (i : A.Chart) {p : ℕ} {T U : A.Model → NativeOrdered A.dimension p (V i)}
    {W : Set A.Model} (hW : IsOpen W) {x : A.Model} (hx : x ∈ W)
    (h : Set.EqOn T U W) :
    orderedCovariantTensor C i T x = orderedCovariantTensor C i U x :=
  covariantTensor_congr_germ C i (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨W, hW.mem_nhds hx, h⟩)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameAtlasConnectionDependence

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameAtlasConnectionDependence
#print axioms addColour_covariant_apply
#print axioms addColour_covariant_ne
#print axioms concrete_same_carrier_connection_change
#print axioms covariantTensor_congr_germ
#print axioms covariantTensor_congr_on_open
