import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD03
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory Manifold
open scoped Simplicial Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023
/-- Exact whole-image containing label for an actual original SMALL simplex. -/
theorem actual_small_simplex_label {Y : Type} [TopologicalSpace Y]
 (K : (Singular (Y:=Y)).Subcomplex) {ι : Type} (U : ι → Set Y) (q : ℕ)
 (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌)) :
 ∃ i, ∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋q⦌) s.val) z ∈ U i := by
 obtain ⟨i,hi⟩ := s.property.2
 exact ⟨i,fun z => hi ⟨z,rfl⟩⟩
/-- Short actual accepted AD03 consumer, preserving the original sigma and
rationalCoeff generator. This is not a Cech total-chain comparison claim. -/
theorem actual_ad03_generator_input {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y)
 {ι : Type} (U : ι → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
 (q : ℕ) (s : (nativeSingular A).toSSet.obj (Opposite.op ⦋q⦌)) (r : rationalCoeff) :
 let K := nativeSingular A
 let hK : AffineClosed K := native_affine_closed SC20.actual AD01Data.actual A
 ∃ N, ∀ j ≥ N, sdIter K hK q j ((K.toSSet.ιChainComplex (R := rationalCoeff) s).hom r) ∈
   LinearMap.range ((smallChainForget K U).f q).hom := by
 exact (AD03Data.actual.native A).eventually_small U hU hcov q
   (((nativeSingular A).toSSet.ιChainComplex (R := rationalCoeff) s).hom r)
#print axioms actual_small_simplex_label
#print axioms actual_ad03_generator_input
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
