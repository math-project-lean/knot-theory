import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullCore

/-!
The actual zeroth-order B01 construction.  The full smooth core is bounded
near the axis by its genuine full-cover representative, and away from the
axis by the original compact exterior.  Its L2 admission is therefore a
theorem, not a condition inserted into the definition of the core.

The pre-inner product is the pullback of the SAME FixedCone.H pairing and is
identified with the original physical integral.  The companion BoundaryL2Completion module uses precisely I03 for the separated
completion and insertion.  No identification of that completion with
the whole of H, no density in H, and no higher-jet assertion is made here.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone ReferenceConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open BoundaryFullCore

def coordinateMap (K : Representative) (n ell : ℕ) (circle0 : Circle) :
    Core K n ell →ₗ[ℝ] (Complement K → RealForm) :=
  (nativeFieldCoordinateMap K (n : ℝ) circle0).comp (nativeFieldMap K n ell)

@[simp] theorem coordinateMap_apply (K : Representative) (n ell : ℕ)
    (circle0 : Circle) (u : Core K n ell) :
    coordinateMap K n ell circle0 u = fieldCoordinates K (n : ℝ) circle0 (nativeField u) := rfl

theorem coordinate_continuous (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (circle0 : Circle) (u : Core K n ell) :
    Continuous (coordinateMap K n ell circle0 u) :=
  smoothNativeField_coordinates_continuous K (by exact_mod_cast hn) circle0 (regular u)

/-- The bound uses a FULL compact cover tube and the actual compact exterior.
It does not impose vanishing at the axis or compact support in Complement K. -/
theorem coordinate_bounded (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (circle0 : Circle) (u : Core K n ell) :
    ∃ C : ℝ, ∀ p : Complement K, ‖coordinateMap K n ell circle0 u p‖ ≤ C := by
  have hRt : innerRadius K < tubeRadius K :=
    (innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)
  have hsub : closedRadialDomain (innerRadius K) ⊆ fullDomain K := by
    intro x hx
    exact lt_of_le_of_lt hx hRt
  have hcover : ContinuousOn (cover u) (closedRadialDomain (innerRadius K)) :=
    (core_fullSmooth u).continuousOn.mono hsub
  obtain ⟨B, hB⟩ := (closedRadialDomain_isCompact (innerRadius K)).bddAbove_image hcover.norm
  obtain ⟨C, hC⟩ :=
    (complementTubeBall_compl_isCompact K (innerRadius_pos K) hRt.le).bddAbove_image
      (coordinate_continuous K hn ell circle0 u).norm.continuousOn
  refine ⟨max B C, ?_⟩
  intro p
  by_cases hp : p ∈ complementTubeBall K (innerRadius K)
  · obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hRt.le p).mp hp
    let x := nativeRegularCoverSection K n p ht
    have hx : ‖x.val.2‖ ≤ innerRadius K := by
      dsimp [x]
      rw [nativeRegularCoverSection_norm]
      exact hr.le
    have he : ‖cover u x.val‖ = ‖coordinateMap K n ell circle0 u p‖ := by
      rw [core_overlap u x, regularCoverCoefficients_norm K hn ell circle0 (nativeField u) x hx]
      dsimp [x]
      rw [nativeRegularCoverSection_covers K hn p ht]
    rw [← he]
    exact (hB ⟨x.val, hx, rfl⟩).trans (le_max_left _ _)
  · exact (hC ⟨p, hp, rfl⟩).trans (le_max_right _ _)

theorem coordinate_memLp (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) (u : Core K n ell) :
    MemLp (coordinateMap K n ell circle0 u) 2 (patchedConeMeasure K (n : ℝ)) := by
  let := patchedConeMeasure_isFinite K hn
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨C, hC⟩ := coordinate_bounded K hn0 ell circle0 u
  exact MemLp.of_bound (coordinate_continuous K hn0 ell circle0 u).aestronglyMeasurable
    C (Filter.Eventually.of_forall hC)

theorem native_memL2 (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) (u : Core K n ell) :
    NativeMemL2 K (n : ℝ) circle0 (nativeField u) :=
  coordinate_memLp K hn ell circle0 u

/-- Zeroth-order insertion has literally the old physical Hilbert codomain. -/
def valueMap (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) : Core K n ell →ₗ[ℝ] FixedCone.H K (n : ℝ) :=
  nativeLinearL2Realization (D := Core K n ell) (X := Complement K) (F := RealForm)
    (patchedConeMeasure K (n : ℝ)) (coordinateMap K n ell circle0)
    (fun u => coordinate_memLp K (n := n) hn ell circle0 u)

theorem valueMap_eq_toH (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) (u : Core K n ell) :
    valueMap K hn ell circle0 u =
      toH K (n : ℝ) circle0 (nativeField u) (native_memL2 K hn ell circle0 u) := rfl

theorem valueMap_ae (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) (u : Core K n ell) :
    (valueMap K hn ell circle0 u : Complement K → RealForm) =ᵐ[patchedConeMeasure K (n : ℝ)]
      fieldCoordinates K (n : ℝ) circle0 (nativeField u) :=
  toH_ae K (n : ℝ) circle0 (nativeField u) (native_memL2 K hn ell circle0 u)

theorem valueMap_inner (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) (u v : Core K n ell) :
    ⟪valueMap K hn ell circle0 u, valueMap K hn ell circle0 v⟫_ℝ =
      ∫ p, extendedInner K (n : ℝ) circle0 p (nativeField u p) (nativeField v p)
        ∂patchedConeMeasure K (n : ℝ) :=
  toH_inner K hn.ne' circle0 (nativeField u) (nativeField v)
    (native_memL2 K hn ell circle0 u) (native_memL2 K hn ell circle0 v)

@[instance_reducible] def pullbackPreInner {D F : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : D →ₗ[ℝ] F) :
    PreInnerProductSpace.Core ℝ D where
  inner u v := ⟪T u, T v⟫_ℝ
  conj_inner_symm u v := inner_conj_symm _ _
  re_inner_nonneg u := real_inner_self_nonneg
  add_left u v w := by rw [map_add, inner_add_left]
  smul_left u v r := by rw [map_smul, inner_smul_left]

@[instance_reducible] def zeroPreInner (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) : PreInnerProductSpace.Core ℝ (Core K n ell) :=
  pullbackPreInner (D := Core K n ell) (F := FixedCone.H K (n : ℝ))
    (valueMap K (n := n) hn ell circle0)

end KnotHolonomy.ContractRevision20261125.P003.BoundaryL2
