import KnotHolonomy.ContractRevision20261030.HilbertFredholmFromLowerRange
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
SOURCE_ONLY until a matching full kernel-on receipt exists.

Only the kernel and cokernel directions needed to compare the original
high-order operator with its same-core low pair. Dense genuine target
readout is sufficient for surjectivity onto the finite low cokernel.
The actual range lift and homogeneous kernel lift remain obligations;
they are not added to the final 03.06 Input. No high-adjoint regularity,
arbitrary maximal-domain equality, or numerical index value is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261030.HilbertIndexFromLowerLifts
open KnotHolonomy.ContractRevision20261030.HilbertFredholmFromLowerRange

variable {X Y X0 Y0 : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup X0] [NormedSpace ℝ X0]
  [NormedAddCommGroup Y0] [NormedSpace ℝ Y0]

/-- The one homogeneous lift, with the two actual faithful readouts,
identifies the kernels. No lift of arbitrary lower-domain elements is used. -/
theorem finrank_kernel_eq_of_commuting_kernel_lift
    (T : X →L[ℝ] Y) (B : X0 →L[ℝ] Y0)
    (I : X →L[ℝ] X0) (J : Y →L[ℝ] Y0)
    (hI : Injective I) (hJ : Injective J)
    (hcommute : ∀ x, J (T x) = B (I x))
    (hkernel : ∀ z, B z = 0 → ∃ x, I x = z) :
    Module.finrank ℝ T.ker = Module.finrank ℝ B.ker := by
  let K : T.ker →ₗ[ℝ] B.ker :=
    (I.toLinearMap.domRestrict T.ker).codRestrict B.ker (by
      intro x
      change B (I x) = 0
      rw [← hcommute]
      have hx : T x = 0 := x.property
      rw [hx, map_zero])
  have hKinj : Injective K := by
    intro x y hxy
    apply Subtype.ext
    apply hI
    exact congrArg Subtype.val hxy
  have hKsurj : Surjective K := by
    intro z
    have hz : B z = 0 := z.property
    obtain ⟨x, hx⟩ := hkernel z hz
    have hx0 : T x = 0 := hJ (by
      rw [hcommute, hx, hz, map_zero])
    refine ⟨⟨x, hx0⟩, ?_⟩
    apply Subtype.ext
    exact hx
  exact (LinearEquiv.ofBijective K ⟨hKinj, hKsurj⟩).finrank_eq

/-- Density of the genuine target readout, not high adjoint regularity,
makes the induced finite Hausdorff cokernel map surjective. Its injectivity
is exactly the one-direction original high-target range lift. -/
theorem finrank_cokernel_eq_of_dense_commuting_range_lift
    (T : X →L[ℝ] Y) (B : X0 →L[ℝ] Y0)
    (I : X →L[ℝ] X0) (J : Y →L[ℝ] Y0)
    (hcommute : ∀ x, J (T x) = B (I x))
    (hJdense : DenseRange J)
    (hclosed : IsClosed (B.range : Set Y0))
    (hfinite : FiniteDimensional ℝ (Y0 ⧸ B.range))
    (hrange : ∀ y, J y ∈ B.range → y ∈ T.range) :
    Module.finrank ℝ (Y ⧸ T.range) =
      Module.finrank ℝ (Y0 ⧸ B.range) := by
  letI : IsClosed (B.range : Set Y0) := hclosed
  letI := hfinite
  have hforward : T.range ≤ B.range.comap J.toLinearMap := by
    rintro y ⟨x, rfl⟩
    exact ⟨I x, (hcommute x).symm⟩
  have hback : B.range.comap J.toLinearMap ≤ T.range := hrange
  let L : (Y ⧸ T.range) →ₗ[ℝ] (Y0 ⧸ B.range) :=
    T.range.mapQ B.range J.toLinearMap hforward
  have hLker : L.ker = ⊥ := by
    change (T.range.mapQ B.range J.toLinearMap hforward).ker = ⊥
    rw [Submodule.ker_mapQ, le_antisymm hback hforward,
      Submodule.mkQ_map_self]
  have hLdense : Dense (L.range : Set (Y0 ⧸ B.range)) := by
    have hq : DenseRange (fun y : Y => B.range.mkQL (J y)) :=
      B.range.mkQ_surjective.denseRange.comp hJdense B.range.mkQL.continuous
    apply hq.mono
    rintro z ⟨y, rfl⟩
    exact ⟨T.range.mkQ y, rfl⟩
  have hLclosed : IsClosed (L.range : Set (Y0 ⧸ B.range)) :=
    L.range.closed_of_finiteDimensional
  have hLsurj : Surjective L := by
    intro z
    have hz := hLdense z
    rw [hLclosed.closure_eq] at hz
    exact hz
  exact (LinearEquiv.ofBijective L
    ⟨LinearMap.ker_eq_bot.mp hLker, hLsurj⟩).finrank_eq

/-- The exact two lifts suffice for high Fredholmness and equality of
indices. The common integer is not assigned a numerical value here. -/
theorem hilbert_fredholm_index_eq_of_dense_commuting_lifts
    (T : X →L[ℝ] Y) (B : X0 →L[ℝ] Y0)
    (I : X →L[ℝ] X0) (J : Y →L[ℝ] Y0)
    (hI : Injective I) (hJ : Injective J) (hJdense : DenseRange J)
    (hcommute : ∀ x, J (T x) = B (I x))
    (hB : B.IsFredholm)
    (hrange : ∀ y, J y ∈ B.range → y ∈ T.range)
    (hkernel : ∀ z, B z = 0 → ∃ x, I x = z) :
    T.IsFredholm ∧ T.index = B.index := by
  refine ⟨hilbert_fredholm_of_injective_commuting_lower_range
    T B I J hI hcommute hB hrange, ?_⟩
  have hker := finrank_kernel_eq_of_commuting_kernel_lift
    T B I J hI hJ hcommute hkernel
  have hcoker := finrank_cokernel_eq_of_dense_commuting_range_lift
    T B I J hcommute hJdense hB.isClosed_range hB.finite_coker hrange
  change T.toLinearMap.index = B.toLinearMap.index
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, hker, hcoker]

#print axioms finrank_kernel_eq_of_commuting_kernel_lift
#print axioms finrank_cokernel_eq_of_dense_commuting_range_lift
#print axioms hilbert_fredholm_index_eq_of_dense_commuting_lifts
end KnotHolonomy.ContractRevision20261030.HilbertIndexFromLowerLifts
end
