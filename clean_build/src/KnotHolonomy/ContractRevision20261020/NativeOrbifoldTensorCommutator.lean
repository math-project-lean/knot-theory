import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutator
import KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck

/-! The literal tensor commutator preserves original orbifold regularity.
Its one full-cover lift is the bilinear commutator of the SAME two
original lifts. Actual fiber conjugation identifies it off the axis;
the original deck law is then derived from that same physical tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorCommutator
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeModelTensorCoefficients

section ModelProduct
variable {n m p r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actualBilinearModelTensor_contDiffOn
    (B : W →L[ℝ] W →L[ℝ] W)
    (a : Model m → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (b : Model m → ContinuousMultilinearMap ℝ (fun _ : Fin r => Model n) W)
    (U : Set (Model m)) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun z => actualBilinearTensorProduct B (a z) (b z)) U := by
  let c : Model m → (Fin (p+r) → Fin n) → W := fun z index =>
    B (a z (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.castAdd r i))))
      (b z (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.natAdd p i))))
  have hc (index : Fin (p+r) → Fin n) : ContDiffOn ℝ ∞ (fun z => c z index) U := by
    have ha' : ContDiffOn ℝ ∞ (fun z => a z
        (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.castAdd r i)))) U :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W
        (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.castAdd r i)))).contDiff.comp_contDiffOn ha
    have hb' : ContDiffOn ℝ ∞ (fun z => b z
        (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.natAdd p i)))) U :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Model n) W
        (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.natAdd p i)))).contDiff.comp_contDiffOn hb
    exact (B.contDiff.comp_contDiffOn ha').clm_apply hb'
  apply (actualModelTensorFromCoefficients_contDiffOn U c hc).congr
  intro z hz
  exact (actualModelTensorFromCoefficients_reconstruct
    (actualBilinearTensorProduct B (a z) (b z))).symm

end ModelProduct

open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeWeakCurvatureConstruction NativeOrbifoldCommutator NativeOrbifoldTensorDeck
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (atlas : OrbifoldAtlas E nu omega)

theorem nativeTensorCommutator_orbifold {p r : ℕ}
    (a : CovariantTensor E p) (b : CovariantTensor E r)
    (ha : OrbifoldSmoothTensor E atlas p a)
    (hb : OrbifoldSmoothTensor E atlas r b) :
    OrbifoldSmoothTensor E atlas (p+r) (nativeTensorCommutator E a b) := by
  intro s
  obtain ⟨fa,hfa,hea,hda⟩ := ha s
  obtain ⟨fb,hfb,heb,hdb⟩ := hb s
  let f := fun z => actualBilinearTensorProduct (commutatorContinuous SU2Model) (fa z) (fb z)
  apply actualOrbifoldSmoothTensorInChart_of_smooth_pullback E (atlas.charts s)
    (nativeTensorCommutator E a b) f
    (actualBilinearModelTensor_contDiffOn (commutatorContinuous SU2Model) fa fb _ hfa hfb)
  intro z v
  change actualCommutator SU2Model
      (fa z.val (fun i => v (Fin.castAdd r i)))
      (fb z.val (fun i => v (Fin.natAdd p i))) =
    (atlas.charts s).fiberIsometry z
      (actualCommutator (E.Fiber (coverPoint nu (atlas.charts s).chart z))
        (a (coverPoint nu (atlas.charts s).chart z)
          (fun i => coverTangent nu (atlas.charts s).chart z (v (Fin.castAdd r i))))
        (b (coverPoint nu (atlas.charts s).chart z)
          (fun i => coverTangent nu (atlas.charts s).chart z (v (Fin.natAdd p i)))))
  rw [hea z,heb z]
  exact (orbifold_actualCommutator E (atlas.charts s) z _ _).symm

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorCommutator
