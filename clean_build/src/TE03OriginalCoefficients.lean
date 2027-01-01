import TE03OriginalSurface

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial TensorProduct BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.OriginalSurface
open PureAW
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

/-- Exact original AW front/back tensor on every product simplex unit. -/
theorem actualAW_generator (p q : ℕ) (s : originalSimplex (SurfaceProduct x d n S) (p+q)) :
    awTotalComponent Σ₀ Σ₀ (p+q) ⟨(p,q),rfl⟩
      ((actualAW x d n S).f (p+q) (originalUnit (SurfaceProduct x d n S) s)) =
    productFaceTensor Σ₀ Σ₀ s (PureAW.awFront p q) (PureAW.awBack p q) :=
  actualAWChainMap_original_unit_component Σ₀ Σ₀ p q s

/-- The selectors in that actual product formula are the accepted original PD01 selectors. -/
theorem actualAW_generator_PD01_faces (p q : ℕ)
    (s : originalSimplex (SurfaceProduct x d n S) (p+q)) :
    awTotalComponent Σ₀ Σ₀ (p+q) ⟨(p,q),rfl⟩
      ((actualAW x d n S).f (p+q) (originalUnit (SurfaceProduct x d n S) s)) =
    originalUnit Σ₀
      (DG01.awFaces Σ₀ p q
        ((TopCat.toSSet.map (actualProductFst Σ₀ Σ₀)).app (Opposite.op ⦋p+q⦌) s)).1 ⊗ₜ[ℚ]
    originalUnit Σ₀
      (DG01.awFaces Σ₀ p q
        ((TopCat.toSSet.map (actualProductSnd Σ₀ Σ₀)).app (Opposite.op ⦋p+q⦌) s)).2 :=
  actualAWChainMap_original_unit_component Σ₀ Σ₀ p q s

/-- The actual signed shuffle on genuine original unit tensor generators. -/
theorem actualShuffle_generator (p q : ℕ)
    (a : originalSimplex Σ₀ p) (b : originalSimplex Σ₀ q) :
    (actualShuffle x d n S).f (p+q)
      (awTotalInclusion Σ₀ Σ₀ (p+q) ⟨(p,q),rfl⟩
        (originalUnit Σ₀ a ⊗ₜ[ℚ] originalUnit Σ₀ b)) =
    shuffleAtUnits Σ₀ Σ₀ a b :=
  actualShuffleChainMap_original_units Σ₀ Σ₀ p q a b

/-- Read the same formula as the finite sum with actual Y-before-X parity. -/
theorem actualShuffle_generator_signed (p q : ℕ)
    (a : originalSimplex Σ₀ p) (b : originalSimplex Σ₀ q) :
    (actualShuffle x d n S).f (p+q)
      (awTotalInclusion Σ₀ Σ₀ (p+q) ⟨(p,q),rfl⟩
        (originalUnit Σ₀ a ⊗ₜ[ℚ] originalUnit Σ₀ b)) =
    ∑ w : ShuffleWord p q, ((-1 : ℤ)^shuffleInversions w) •
      originalUnit (SurfaceProduct x d n S) (shuffleSimplex Σ₀ Σ₀ a b w) :=
  actualShuffleChainMap_original_units Σ₀ Σ₀ p q a b

/-- The canonical tensor total still has the original Koszul-signed component differential. -/
theorem actualTensor_d_component (k : ℕ) (b : Bidegree k)
    (z : (SurfaceTensor x d n S).X (k+1)) :
    awTotalComponent Σ₀ Σ₀ k b ((SurfaceTensor x d n S).d (k+1) k z) =
      (leftTensorBoundary Σ₀ Σ₀ b.1.1 b.1.2).hom
        (awTotalComponent Σ₀ Σ₀ (k+1) (leftSourceIndex b) z) +
      ((-1 : ℤ)^b.1.1) •
        (rightTensorBoundary Σ₀ Σ₀ b.1.1 b.1.2).hom
          (awTotalComponent Σ₀ Σ₀ (k+1) (rightSourceIndex b) z) := by
  change awTotalComponent Σ₀ Σ₀ k b ((awTotalComplex Σ₀ Σ₀).d (k+1) k z) = _
  rw [awTotalComplex_d]
  exact awTotalBoundary_component Σ₀ Σ₀ k b z

/-- Bundled AW commutes with the actual two differentials. -/
theorem actualAW_commutes (k : ℕ) :
    (actualAW x d n S).f (k+1) ≫ (SurfaceTensor x d n S).d (k+1) k =
      (SurfaceChains x d n S).d (k+1) k ≫ (actualAW x d n S).f k :=
  (actualAW x d n S).comm (k+1) k

/-- Bundled shuffle commutes with the same two differentials. -/
theorem actualShuffle_commutes (k : ℕ) :
    (actualShuffle x d n S).f (k+1) ≫ (SurfaceChains x d n S).d (k+1) k =
      (SurfaceTensor x d n S).d (k+1) k ≫ (actualShuffle x d n S).f k :=
  (actualShuffle x d n S).comm (k+1) k

/-- All-degree AW naturality into the actual surface, including its literal subspaces. -/
theorem actualAW_natural_into {U V : TopCat.{0}} (f : U ⟶ Σ₀) (g : V ⟶ Σ₀) (k : ℕ) :
    (originalChainPush (actualProductMap f g)).f k ≫ (actualAW x d n S).f k =
      (actualAWChainMap U V).f k ≫ originalTotalTensorPush f g k :=
  awTotalMap_naturality f g k

/-- All-degree AW naturality out of the actual surface. -/
theorem actualAW_natural_from {U V : TopCat.{0}} (f : Σ₀ ⟶ U) (g : Σ₀ ⟶ V) (k : ℕ) :
    (originalChainPush (actualProductMap f g)).f k ≫ (actualAWChainMap U V).f k =
      (actualAW x d n S).f k ≫ originalTotalTensorPush f g k :=
  awTotalMap_naturality f g k

/-- All-degree shuffle naturality into the actual surface. -/
theorem actualShuffle_natural_into {U V : TopCat.{0}} (f : U ⟶ Σ₀) (g : V ⟶ Σ₀) (k : ℕ) :
    (actualShuffleChainMap U V).f k ≫ (originalChainPush (actualProductMap f g)).f k =
      originalTotalTensorPush f g k ≫ (actualShuffle x d n S).f k :=
  actualShuffleChainMap_chainPush f g k

/-- All-degree shuffle naturality out of the actual surface. -/
theorem actualShuffle_natural_from {U V : TopCat.{0}} (f : Σ₀ ⟶ U) (g : Σ₀ ⟶ V) (k : ℕ) :
    (actualShuffle x d n S).f k ≫ (originalChainPush (actualProductMap f g)).f k =
      originalTotalTensorPush f g k ≫ (actualShuffleChainMap U V).f k :=
  actualShuffleChainMap_chainPush f g k

/-- The accepted PD01 generator convention actually applied on the same original Sigma. -/
theorem actualPD01_generator (p q : ℕ)
    (A : (DG01.RationalCap.awQChains Σ₀).X p ⟶ DG01.coeff)
    (s : DG01.simplex Σ₀ (p+q)) :
    (TopCat.toSSet.obj Σ₀).ιChainComplex s ≫ PD01Data.actual.cap Σ₀ p q A =
      (TopCat.toSSet.obj Σ₀).ιChainComplex (DG01.awFaces Σ₀ p q s).1 ≫ A ≫
      (TopCat.toSSet.obj Σ₀).ιChainComplex (DG01.awFaces Σ₀ p q s).2 :=
  PD01Data.actual.generator Σ₀ p q A s

/-- The accepted PD02 naturality convention actually applied to original Sigma endomorphisms. -/
theorem actualPD02_natural (f : Σ₀ ⟶ Σ₀) (p q : ℕ)
    (A : (DG01.RationalCap.awQChains Σ₀).X p ⟶ DG01.coeff) :
    (DG01.RationalCap.qPush f).f (p+q) ≫ PD01Data.actual.cap Σ₀ p q A =
      PD01Data.actual.cap Σ₀ p q ((DG01.RationalCap.qPush f).f p ≫ A) ≫
        (DG01.RationalCap.qPush f).f q :=
  PD02Data.actual.natural f p q A

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.OriginalSurface
