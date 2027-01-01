import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Basic

/-! Finite coordinate reconstruction of complex-valued rational linear maps.
Only finitely many test vectors are reconstructed.  No assertion is made
that an arbitrary complex cochain has a finite rational tensor expansion. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing

abbrev ScalarIndex := Module.Free.ChooseBasisIndex ℚ ℂ
def scalarBasis : Module.Basis ScalarIndex ℚ ℂ := Module.Free.chooseBasis ℚ ℂ

def scalarCoordinate (i : ScalarIndex) : ℂ →ₗ[ℚ] ℚ where
  toFun z := scalarBasis.repr z i
  map_add' z w := by simp
  map_smul' c z := by simp

def scalarPart (S : Finset ScalarIndex) : ℂ →ₗ[ℚ] ℂ where
  toFun z := ∑ i ∈ S, scalarCoordinate i z • scalarBasis i
  map_add' z w := by simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem scalarPart_apply (S : Finset ScalarIndex) (z : ℂ) :
    scalarPart S z = ∑ i ∈ S, scalarCoordinate i z • scalarBasis i := rfl

theorem scalarPart_eq (S : Finset ScalarIndex) (z : ℂ)
    (h : (scalarBasis.repr z).support ⊆ S) : scalarPart S z = z := by
  have hs := (scalarBasis.repr z).sum_of_support_subset h
    (fun i c => c • scalarBasis i) (by intros; simp)
  exact hs.symm.trans (scalarBasis.linearCombination_repr z)

theorem exists_finite_coordinates {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : V →ₗ[ℚ] ℂ) (T : Finset V) :
    ∃ S : Finset ScalarIndex, ∀ U, S ⊆ U → ∀ v ∈ T, scalarPart U (a v) = a v := by
  classical
  refine ⟨T.biUnion (fun v => (scalarBasis.repr (a v)).support), ?_⟩
  intro U hU v hv
  apply scalarPart_eq
  intro i hi
  exact hU (Finset.mem_biUnion.mpr ⟨v, hv, hi⟩)

def coordinateMap {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : V →ₗ[ℚ] ℂ) (i : ScalarIndex) : V →ₗ[ℚ] ℚ :=
  (scalarCoordinate i).comp a

def partialMap {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : V →ₗ[ℚ] ℂ) (S : Finset ScalarIndex) : V →ₗ[ℚ] ℂ :=
  (scalarPart S).comp a

theorem coordinateMap_closed {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (d : W →ₗ[ℚ] V) (a : V →ₗ[ℚ] ℂ) (ha : a.comp d = 0) (i : ScalarIndex) :
    (coordinateMap a i).comp d = 0 := by
  rw [coordinateMap, LinearMap.comp_assoc, ha, LinearMap.comp_zero]

theorem partialMap_closed {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (d : W →ₗ[ℚ] V) (a : V →ₗ[ℚ] ℂ) (ha : a.comp d = 0) (S : Finset ScalarIndex) :
    (partialMap a S).comp d = 0 := by
  rw [partialMap, LinearMap.comp_assoc, ha, LinearMap.comp_zero]

theorem partialMap_apply {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : V →ₗ[ℚ] ℂ) (S : Finset ScalarIndex) (v : V) :
    partialMap a S v = ∑ i ∈ S, coordinateMap a i v • scalarBasis i := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
