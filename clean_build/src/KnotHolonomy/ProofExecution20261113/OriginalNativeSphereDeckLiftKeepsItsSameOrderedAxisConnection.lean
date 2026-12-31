import KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
open Set Filter MeasureTheory Matrix Bundle Manifold
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection

universe u

def ExpectedActualType0 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let axis := RoundS4CyclicGeometry.axis
    let Saxis := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let J := 𝓡 2
    ∃ axisEquiv : Saxis ≃ₜ {p : X4 // p ∈ axis},
      let emb := fun p : Saxis => (axisEquiv p).1
      (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) ∧
      ContMDiff J I ∞ emb
)

def ExpectedActualType1 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let axis := RoundS4CyclicGeometry.axis
    let Saxis := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let J := 𝓡 2
    ∀ axisEquiv : Saxis ≃ₜ {p : X4 // p ∈ axis},
    let emb := fun p : Saxis => (axisEquiv p).1
    (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) →
    ContMDiff J I ∞ emb →
    let coord := fun (i : Bool) (p : X4) =>
      if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p
    
      ∀ (i : Bool) (p : Saxis) (v : TangentSpace J p),
        (emb p) ∈ (if i then RoundS4CyclicGeometry.chartInfinityOPH.source else RoundS4CyclicGeometry.chartZeroOPH.source) →
        KnotHolonomy.FullContracts20261013.ASDGeometry.normalProjection
          (show KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 from mfderiv I 𝓘(ℝ,E) (coord i) (emb p) (mfderiv J I emb p v)) = 0
)

def ExpectedActualType2 : Prop := (
  ∀ (ν ell : ℕ) [NeZero ν],
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    let gen : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
    let lamPlus := (tau gen : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0
    let lamMinus := (tau gen : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 1 1
    0 < 2 * ell → 2 * ell < ν →
    
      lamPlus ≠ lamMinus ∧ lamPlus * lamMinus = 1 ∧ ‖lamPlus‖ = 1 ∧ ‖lamMinus‖ = 1 ∧
      (tau gen : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 1 = 0 ∧ (tau gen : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 1 0 = 0
)

def ExpectedActualType3 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let axis := RoundS4CyclicGeometry.axis
    ∀ (ν ell : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    (∀ p, move 1 p = p) →
    (∀ d d' p, move (d' * d) p = move d' (move d p)) →
    (∀ d, ContMDiff I I ∞ (move d)) →
    (∀ p ∈ axis, ∀ d, move d p = p) →
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    (∀ d i p, p ∈ W i ↔ move d p ∈ W i) →
    (∀ d i j p, p ∈ W i → p ∈ W j → g i j (move d p) = tau d * g i j p * (tau d)⁻¹) →
    0 < 2 * ell → 2 * ell < ν →
    
      ∀ i j p, p ∈ axis → p ∈ W i → p ∈ W j →
        let M := (g i j p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        M 0 1 = 0 ∧ M 1 0 = 0 ∧ ‖M 0 0‖ = 1
)

def ExpectedActualType4 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    ∀ (N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} X4)
      (Zℝ : VectorBundleCore ℝ X4 F Bool) (Zℂ : VectorBundleCore ℂ X4 F Bool),
    Zℂ.toFiberBundleCore = Zℝ.toFiberBundleCore →
    (∀ i j p v, Zℂ.coordChange i j p v = Matrix.toEuclideanLin (g i j p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) v) →
    Zℂ.baseSet = W → Zℝ.baseSet = W → Zℂ.indexAt = indexAt → Zℝ.indexAt = indexAt →
    N.Fiber = Zℝ.Fiber → HEq N.totalTopology Zℝ.toTopologicalSpace →
    HEq N.fiberBundle Zℝ.fiberBundle → HEq N.complexVectorBundle Zℂ.vectorBundle →
    (∀ p : X4, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup F)) →
    (∀ p : X4, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ F)) →
    
      ∃ readFiber : ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] F,
        (∀ i p (hp : p ∈ W i), HEq (fun z : N.Fiber p => readFiber i p hp z)
          (fun z : Zℂ.Fiber p => ((Zℂ.localTriv i) (⟨p,z⟩ : Zℂ.TotalSpace)).2)) ∧
        ∀ i p (hp : p ∈ W i) z, ‖readFiber i p hp z‖ = ‖z‖
)

def ExpectedActualType5 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
    let axis := RoundS4CyclicGeometry.axis
    ∀ (ν ell : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    (∀ p, move 1 p = p) →
    (∀ d d' p, move (d' * d) p = move d' (move d p)) →
    (∀ d, ContMDiff I I ∞ (move d)) →
    (∀ p ∈ axis, ∀ d, move d p = p) →
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    (∀ d i p, p ∈ W i ↔ move d p ∈ W i) →
    (∀ d i j p, p ∈ W i → p ∈ W j → g i j (move d p) = tau d * g i j p * (tau d)⁻¹) →
    ∀ (N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} X4)
      (readFiber : ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] F),
    (∀ i p hi v, ‖readFiber i p hi v‖ = ‖v‖) →
    (∀ i j p hi hj v, readFiber j p hj v =
      Matrix.toEuclideanLin (g i j p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) (readFiber i p hi v)) →
    (∀ i, ∃ tr : OpenPartialHomeomorph (Bundle.TotalSpace F N.Fiber) (X4 × F),
      tr.source = {z | z.1 ∈ W i} ∧ tr.target = W i ×ˢ (Set.univ : Set F) ∧
      (∀ p (hp : p ∈ W i) (v : N.Fiber p), tr ⟨p,v⟩ = (p, readFiber i p hp v)) ∧
      @ContMDiffOn ℝ _ (E × F) _ _ (ModelProd E F) _ (I.prod 𝓘(ℝ,F))
        (Bundle.TotalSpace F N.Fiber) _ _
        F _ _ F _ 𝓘(ℝ,F) F _ (chartedSpaceSelf F) ∞ (fun z => (tr z).2) tr.source ∧
      ∀ p : X4, @ContMDiffOn ℝ _ (E × F) _ _ (E × F) _ 𝓘(ℝ,E × F)
        (E × F) _ (chartedSpaceSelf (E × F))
        (E × F) _ _ (ModelProd E F) _ (I.prod 𝓘(ℝ,F)) (Bundle.TotalSpace F N.Fiber) _ _ ∞
        (fun z : E × F => tr.symm ((extChartAt I p).symm z.1, z.2))
        {z : E × F | z.1 ∈ (extChartAt I p).target ∧ (extChartAt I p).symm z.1 ∈ W i}) →
    (∀ i p hi v w, N.determinant p ![v,w] =
      (readFiber i p hi v) 0 * (readFiber i p hi w) 1 -
        (readFiber i p hi v) 1 * (readFiber i p hi w) 0) →
    
      ∃ lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p),
        let total := fun d (z : Bundle.TotalSpace F N.Fiber) =>
          (⟨move d z.1, lift d z.1 z.2⟩ : Bundle.TotalSpace F N.Fiber)
        (∀ d i p (hi : p ∈ W i) (hm : move d p ∈ W i) v, readFiber i (move d p) hm (lift d p v) =
          Matrix.toEuclideanLin (tau d : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) (readFiber i p hi v)) ∧
        (∀ z, total 1 z = z) ∧ (∀ d d' z, total (d' * d) z = total d' (total d z)) ∧
        (∀ d, ContMDiff (I.prod 𝓘(ℝ,F)) (I.prod 𝓘(ℝ,F)) ∞ (total d)) ∧
        ∀ d p v w, N.determinant (move d p) ![lift d p v,lift d p w] = N.determinant p ![v,w]
)

def ExpectedActualType6 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
    let axis := RoundS4CyclicGeometry.axis
    ∀ (ν ell : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    let gen : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
    let lamPlus := (tau gen : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0
    (∀ p, move 1 p = p) →
    (∀ d d' p, move (d' * d) p = move d' (move d p)) →
    (∀ d, ContMDiff I I ∞ (move d)) →
    (∀ p ∈ axis, ∀ d, move d p = p) →
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    (∀ d i p, p ∈ W i ↔ move d p ∈ W i) →
    (∀ d i j p, p ∈ W i → p ∈ W j → g i j (move d p) = tau d * g i j p * (tau d)⁻¹) →
    ∀ (N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} X4)
      (readFiber : ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] F),
    (∀ i p hi v, ‖readFiber i p hi v‖ = ‖v‖) →
    (∀ i j p hi hj v, readFiber j p hj v =
      Matrix.toEuclideanLin (g i j p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) (readFiber i p hi v)) →
    ∀ lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p),
    (∀ d i p (hi : p ∈ W i) (hm : move d p ∈ W i) v, readFiber i (move d p) hm (lift d p v) =
      Matrix.toEuclideanLin (tau d : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) (readFiber i p hi v)) →
    0 < 2 * ell → 2 * ell < ν →
    
      let projCoord : F →ₗ[ℂ] F := Matrix.toEuclideanLin !![1,0;0,0]
      ∃ (projPlus : ∀ p : X4, p ∈ axis → N.Fiber p →L[ℂ] N.Fiber p)
        (L : ∀ p : X4, p ∈ axis → Submodule ℂ (N.Fiber p)),
        (∀ p hp, L p hp = LinearMap.range (projPlus p hp).toLinearMap ∧ Module.finrank ℂ (L p hp) = 1 ∧
          ∀ v, projPlus p hp (projPlus p hp v) = projPlus p hp v) ∧
        (∀ p (hp : p ∈ axis) (hf : move gen p = p) v,
          v ∈ L p hp ↔ cast (congrArg N.Fiber hf) (lift gen p v) = lamPlus • v) ∧
        ∀ i p (hp : p ∈ axis) (hi : p ∈ W i) v, readFiber i p hi (projPlus p hp v) = projCoord (readFiber i p hi v) ∧
          (v ∈ L p hp ↔ (readFiber i p hi v) 1 = 0)
)

def ExpectedActualType7 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let axis := RoundS4CyclicGeometry.axis
    let Saxis := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let J := 𝓡 2
    ∀ (ν ell : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    (∀ p, move 1 p = p) →
    (∀ d d' p, move (d' * d) p = move d' (move d p)) →
    (∀ d, ContMDiff I I ∞ (move d)) →
    (∀ p ∈ axis, ∀ d, move d p = p) →
    ∀ axisEquiv : Saxis ≃ₜ {p : X4 // p ∈ axis},
    let emb := fun p : Saxis => (axisEquiv p).1
    (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) →
    ContMDiff J I ∞ emb →
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    
      ∀ aForm : Bool → Fin 2 → Fin 2 → (p : X4) → TangentSpace I p →L[ℝ] ℂ,
      let M := fun i (p : X4) v => Matrix.of (fun a b => aForm i a b p v)
      (∀ i p d (v : TangentSpace I p), p ∈ W i → M i (move d p) (mfderiv I I (move d) p v) =
        (tau d : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * M i p v * ((tau d)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)) →
      (∀ i p (v : TangentSpace I p), p ∈ W i → (M i p v)ᴴ = -(M i p v)) →
      0 < 2 * ell → 2 * ell < ν →
    
      ∀ i p (v : TangentSpace J p), emb p ∈ W i →
        let av := M i (emb p) (mfderiv J I emb p v)
        av 0 1 = 0 ∧ av 1 0 = 0 ∧ star (av 0 0) = -(av 0 0)
)

def ExpectedActualType8 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let axis := RoundS4CyclicGeometry.axis
    let Saxis := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let J := 𝓡 2
    ∀ (ν ell : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    (∀ p, move 1 p = p) →
    (∀ d d' p, move (d' * d) p = move d' (move d p)) →
    (∀ d, ContMDiff I I ∞ (move d)) →
    (∀ p ∈ axis, ∀ d, move d p = p) →
    ∀ axisEquiv : Saxis ≃ₜ {p : X4 // p ∈ axis},
    let emb := fun p : Saxis => (axisEquiv p).1
    (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) →
    ContMDiff J I ∞ emb →
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    (∀ i p, p ∈ W i → g i i p = 1) →
    (∀ i j k p, p ∈ W i → p ∈ W j → p ∈ W k → g j k p * g i j p = g i k p) →
    (∀ d i p, p ∈ W i ↔ move d p ∈ W i) →
    (∀ d i j p, p ∈ W i → p ∈ W j → g i j (move d p) = tau d * g i j p * (tau d)⁻¹) →
    0 < 2 * ell → 2 * ell < ν →
    let Waxis := fun i => emb ⁻¹' W i
    let t := fun i j p => (g i j (emb p) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0
    
    (∀ i p, p ∈ Waxis i → t i i p = 1) ∧
    (∀ i j k p, p ∈ Waxis i → p ∈ Waxis j → p ∈ Waxis k → t j k p * t i j p = t i k p) ∧
    (∀ i j p, p ∈ Waxis i → p ∈ Waxis j → ‖t i j p‖ = 1)
)

def ExpectedActualType9 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let axis := RoundS4CyclicGeometry.axis
    let Saxis := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let J := 𝓡 2
    ∀ (ν ell : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    (∀ p, move 1 p = p) →
    (∀ d d' p, move (d' * d) p = move d' (move d p)) →
    (∀ d, ContMDiff I I ∞ (move d)) →
    (∀ p ∈ axis, ∀ d, move d p = p) →
    ∀ axisEquiv : Saxis ≃ₜ {p : X4 // p ∈ axis},
    let emb := fun p : Saxis => (axisEquiv p).1
    (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) →
    ContMDiff J I ∞ emb →
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    (∀ i p, p ∈ W i → g i i p = 1) →
    (∀ i j k p, p ∈ W i → p ∈ W j → p ∈ W k → g j k p * g i j p = g i k p) →
    (∀ d i p, p ∈ W i ↔ move d p ∈ W i) →
    (∀ d i j p, p ∈ W i → p ∈ W j → g i j (move d p) = tau d * g i j p * (tau d)⁻¹) →
    0 < 2 * ell → 2 * ell < ν →
    let Waxis := fun i => emb ⁻¹' W i
    let Jaxis := indexAt ∘ emb
    let t := fun i j p => (g i j (emb p) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0
    (∀ i j, ContMDiffOn J 𝓘(ℝ,ℂ) ∞ (t i j) (Waxis i ∩ Waxis j)) →
      
      ∃ (Zr : VectorBundleCore ℝ Saxis ℂ Bool) (Zc : VectorBundleCore ℂ Saxis ℂ Bool),
        Zr.toFiberBundleCore = Zc.toFiberBundleCore ∧
        Zr.baseSet = Waxis ∧ Zc.baseSet = Waxis ∧ Zr.indexAt = Jaxis ∧ Zc.indexAt = Jaxis ∧
        (∀ i j p z, Zc.coordChange i j p z = t i j p * z) ∧
        (∀ i j p z, Zr.coordChange i j p z = Zc.coordChange i j p z) ∧ Nonempty (Zr.IsContMDiff J ∞)
)

def ExpectedActualType10 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let axis := RoundS4CyclicGeometry.axis
    let Saxis := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let J := 𝓡 2
    ∀ axisEquiv : Saxis ≃ₜ {p : X4 // p ∈ axis},
    let emb := fun p : Saxis => (axisEquiv p).1
    (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) →
    ContMDiff J I ∞ emb →
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    let Waxis := fun i => emb ⁻¹' W i
    let Jaxis := indexAt ∘ emb
    let t := fun i j p => (g i j (emb p) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0
    
      ∀ (Zr : VectorBundleCore ℝ Saxis ℂ Bool) (sm : Zr.IsContMDiff J ∞),
      Zr.baseSet = Waxis → Zr.indexAt = Jaxis →
      (∀ i j p z, Zr.coordChange i j p z = t i j p * z) →
      ∀ aForm : Bool → Fin 2 → Fin 2 → (p : X4) → TangentSpace I p →L[ℝ] ℂ,
      let a := fun i (p : Saxis) => (aForm i 0 0 (emb p)).comp (mfderiv J I emb p)
      (∀ i, ContMDiffOn J (J.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) ∞
        (fun p : Saxis => (⟨p,a i p⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
          (fun p : Saxis => TangentSpace J p →L[ℝ] ℂ))) (Waxis i)) →
      (∀ i j p (v : TangentSpace J p), p ∈ Waxis i → p ∈ Waxis j →
        mvfderiv J (t j i) p v = t j i p * a j p v - a i p v * t j i p) →
      letI : Zr.IsContMDiff J ∞ := sm
      letI : ∀ p : Saxis, NormedAddCommGroup (Zr.Fiber p) := fun _ => inferInstanceAs (NormedAddCommGroup ℂ)
      letI : ∀ p : Saxis, NormedSpace ℝ (Zr.Fiber p) := fun _ => inferInstanceAs (NormedSpace ℝ ℂ)
      ∃ conn : CovariantDerivative J ℂ Zr.Fiber, CovariantDerivative.ContMDiffCovariantDerivative conn ∞ ∧
        ∀ (i : Bool) (s : (p : Saxis) → Zr.Fiber p) (p : Saxis), p ∈ Waxis i →
          MDifferentiableAt J (J.prod 𝓘(ℝ,ℂ)) (fun q : Saxis => (⟨q,s q⟩ : Zr.TotalSpace)) p →
          ∀ v : TangentSpace J p, ((Zr.localTriv i) (⟨p,conn s p v⟩ : Zr.TotalSpace)).2 =
            (mvfderiv J (fun q : Saxis => ((Zr.localTriv i) (⟨q,s q⟩ : Zr.TotalSpace)).2) p v) +
              a i p v * ((Zr.localTriv i) (⟨p,s p⟩ : Zr.TotalSpace)).2
)

def ExpectedActualType11 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
    let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
    let I := 𝓘(ℝ, E)
    let axis := RoundS4CyclicGeometry.axis
    let Saxis := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let J := 𝓡 2
    ∀ axisEquiv : Saxis ≃ₜ {p : X4 // p ∈ axis},
    let emb := fun p : Saxis => (axisEquiv p).1
    (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) →
    ContMDiff J I ∞ emb →
    ∀ (W : Bool → Set X4) (indexAt : X4 → Bool) (g : Bool → Bool → X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ i, IsOpen (W i)) → (∀ p, p ∈ W (indexAt p)) →
    let t := fun i j p => (g i j (emb p) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0
    
      ∀ (R : ℝ) (C : Metric.sphere (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2), 0 < R →
      (∀ (θ : Metric.sphere (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1), g true false (RoundS4CyclicGeometry.chartInfinity (R • θ.1)) = C θ) →
      ∀ (θ : Metric.sphere (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1), KnotHolonomy.FullContracts20261013.ASDGeometry.normalProjection θ.1 = 0 →
        ∃ p : Saxis, emb p = RoundS4CyclicGeometry.chartInfinity (R • θ.1) ∧ t true false p = (C θ : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0
)


section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev A182X := RoundS4CyclicGeometry.S4
private abbrev A182E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
private abbrev A182F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
private abbrev A182I := 𝓘(ℝ,A182E)
private abbrev A182IF := A182I.prod 𝓘(ℝ,A182F)
private abbrev A182N := KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} A182X
private abbrev A182Tot (N : A182N) := Bundle.TotalSpace A182F N.Fiber
private theorem agy182_smooth_total_of_same_atlas
    (N : A182N) (W : Bool → Set A182X) (indexAt : A182X → Bool)
    (hCover : ∀ p, p ∈ W (indexAt p))
    (base : A182X → A182X) (op : A182F →L[ℝ] A182F)
    (hBase : ContMDiff A182I A182I ∞ base)
    (hStable : ∀ i p, p ∈ W i → base p ∈ W i)
    (readFiber : ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] A182F)
    (bone : ∀ p : A182X, N.Fiber p → N.Fiber (base p))
    (hRead : ∀ i (p : A182X) (hp : p ∈ W i) (hb : base p ∈ W i) v,
      readFiber i (base p) hb (bone p v) = op (readFiber i p hp v))
    (hTr : ∀ i, ∃ tr : OpenPartialHomeomorph (A182Tot N) (A182X × A182F),
      tr.source = {z | z.1 ∈ W i} ∧ tr.target = W i ×ˢ (Set.univ : Set A182F) ∧
      (∀ p (hp : p ∈ W i) (v : N.Fiber p), tr ⟨p,v⟩ = (p, readFiber i p hp v)) ∧
      @ContMDiffOn ℝ _ (A182E × A182F) _ _ (ModelProd A182E A182F) _ A182IF
        (A182Tot N) _ _
        A182F _ _ A182F _ 𝓘(ℝ,A182F) A182F _ (chartedSpaceSelf A182F) ∞ (fun z => (tr z).2) tr.source ∧
      ∀ p : A182X, @ContMDiffOn ℝ _ (A182E × A182F) _ _ (A182E × A182F) _ 𝓘(ℝ,A182E × A182F)
        (A182E × A182F) _ (chartedSpaceSelf (A182E × A182F))
        (A182E × A182F) _ _ (ModelProd A182E A182F) _ A182IF (A182Tot N) _ _ ∞
        (fun z : A182E × A182F => tr.symm ((extChartAt A182I p).symm z.1, z.2))
        {z : A182E × A182F | z.1 ∈ (extChartAt A182I p).target ∧
          (extChartAt A182I p).symm z.1 ∈ W i}) :
    ContMDiff A182IF A182IF ∞
      (fun z : A182Tot N => (⟨base z.1, bone z.1 z.2⟩ : A182Tot N)) := by
  intro z
  let i := indexAt z.1
  let p := base z.1
  let c := extChartAt A182I p
  obtain ⟨tr, hSrc, _hTgt, hReadTr, hForward, hBack⟩ := hTr i
  have hz : z ∈ tr.source := by
    rw [hSrc]
    exact hCover z.1
  have hPr : ContMDiffAt A182IF A182I ∞ (fun w : A182Tot N => w.1) z :=
    (Bundle.contMDiff_proj (E := N.Fiber)).contMDiffAt
  have hb : ContMDiffAt A182IF A182I ∞ (fun w : A182Tot N => base w.1) z :=
    hBase.contMDiffAt.comp z hPr
  let phi : A182Tot N → A182E × A182F := fun w => (c (base w.1), op (tr w).2)
  have hChart : ContMDiffAt A182IF 𝓘(ℝ,A182E) ∞ (fun w : A182Tot N => c (base w.1)) z :=
    (contMDiffAt_extChartAt (I := A182I) (x := p)).comp z hb
  have hFib : ContMDiffAt A182IF 𝓘(ℝ,A182F) ∞ (fun w : A182Tot N => op (tr w).2) z :=
    op.contDiff.comp_contMDiffAt (hForward.contMDiffAt (tr.open_source.mem_nhds hz))
  have hPhi : ContMDiffAt A182IF 𝓘(ℝ,A182E × A182F) ∞ phi z :=
    hChart.prodMk_space hFib
  let dom : Set (A182E × A182F) := {y | y.1 ∈ c.target ∧ c.symm y.1 ∈ W i}
  let invC : A182E × A182F → A182Tot N := fun y => tr.symm (c.symm y.1, y.2)
  have hInv : ContMDiffOn 𝓘(ℝ,A182E × A182F) A182IF ∞ invC dom := hBack p
  have hETr : ∀ᶠ w in 𝓝 z, w ∈ tr.source := tr.open_source.mem_nhds hz
  have hEC : ∀ᶠ w in 𝓝 z, base w.1 ∈ c.source :=
    hb.continuousAt (extChartAt_source_mem_nhds (I := A182I) p)
  have hDom : phi ⁻¹' dom ∈ 𝓝 z := by
    filter_upwards [hETr, hEC] with w hw hc
    have hwI : w.1 ∈ W i := by simpa only [hSrc, Set.mem_ofPred_eq] using hw
    exact ⟨c.map_source hc, (c.left_inv hc).symm ▸ hStable i w.1 hwI⟩
  have hAt : z ∈ phi ⁻¹' dom := mem_of_mem_nhds hDom
  have hHere : phi z ∈ dom := hAt
  have hPhiWithin : ContMDiffWithinAt A182IF 𝓘(ℝ,A182E × A182F) ∞ phi (phi ⁻¹' dom) z :=
    hPhi.contMDiffWithinAt
  have hMap : MapsTo phi (phi ⁻¹' dom) dom := fun _ h => h
  have hComp : ContMDiffAt A182IF A182IF ∞ (invC ∘ phi) z :=
    ((hInv (phi z) hHere).comp z hPhiWithin hMap).contMDiffAt hDom
  apply hComp.congr_of_eventuallyEq
  filter_upwards [hETr, hEC] with w hw hc
  have hwI : w.1 ∈ W i := by simpa only [hSrc, Set.mem_ofPred_eq] using hw
  have hm : base w.1 ∈ W i := hStable i w.1 hwI
  have hOut : (⟨base w.1, bone w.1 w.2⟩ : A182Tot N) ∈ tr.source := by
    rw [hSrc]
    exact hm
  have hr : tr (⟨base w.1, bone w.1 w.2⟩ : A182Tot N) =
      (base w.1, op (tr w).2) := by
    rw [hReadTr _ hm, hRead i w.1 hwI hm]
    have hwtr : tr w = (w.1, readFiber i w.1 hwI w.2) := hReadTr w.1 hwI w.2
    rw [hwtr]
  change (⟨base w.1, bone w.1 w.2⟩ : A182Tot N) =
    tr.symm (c.symm (c (base w.1)), op (tr w).2)
  rw [c.left_inv hc, ← hr, tr.left_inv hOut]

private abbrev A182M := KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
private abbrev A182G := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2
private abbrev A182D := OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
private abbrev a182tau := OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift
private abbrev a182U (M : A182M) : A182F →L[ℂ] A182F :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

private theorem a182U_mul (M L : A182M) (v : A182F) : a182U (M * L) v = a182U M (a182U L v) := by
  apply WithLp.ofLp_injective 2
  change (M * L) *ᵥ WithLp.ofLp v = M *ᵥ (L *ᵥ WithLp.ofLp v)
  exact (Matrix.mulVec_mulVec (WithLp.ofLp v) M L).symm

private theorem a182U_one (v : A182F) : a182U 1 v = v := by
  apply WithLp.ofLp_injective 2
  exact Matrix.one_mulVec _

private theorem a182_norm (g : A182G) (v : A182F) : ‖a182U (g : A182M) v‖ = ‖v‖ := by
  have hInner (s t : A182F) : inner ℂ s t = star (WithLp.ofLp s) ⬝ᵥ WithLp.ofLp t := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (s i) (t i) = star (s i) * t i
    exact RCLike.inner_apply' _ _
  apply ((a182U (g : A182M)).norm_map_iff_adjoint_comp_self.mpr ?_) v
  apply (a182U (g : A182M)).inner_map_map_iff_adjoint_comp_self.mp
  intro s t
  rw [hInner, hInner]
  let M : A182M := g
  change star (M *ᵥ WithLp.ofLp s) ⬝ᵥ (M *ᵥ WithLp.ofLp t) =
    star (WithLp.ofLp s) ⬝ᵥ WithLp.ofLp t
  have hu : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp g.prop.1
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

private def a182_model_iso (g : A182G) : A182F ≃ₗᵢ[ℂ] A182F :=
  ⟨{ toFun := a182U (g : A182M)
     invFun := a182U (↑(g⁻¹ : A182G) : A182M)
     left_inv := by
       intro v
       rw [← a182U_mul]
       exact (congrArg (fun q : A182G => a182U (q : A182M) v) (inv_mul_cancel g)).trans
         (a182U_one v)
     right_inv := by
       intro v
       rw [← a182U_mul]
       exact (congrArg (fun q : A182G => a182U (q : A182M) v) (mul_inv_cancel g)).trans
         (a182U_one v)
     map_add' := map_add _
     map_smul' := map_smul _ }, a182_norm g⟩

private abbrev a182_detpair (v w : A182F) : ℂ := v 0 * w 1 - v 1 * w 0

private theorem a182_detpair_preserve (g : A182G) (s t : A182F) :
    a182_detpair (a182U (g : A182M) s) (a182U (g : A182M) t) = a182_detpair s t := by
  let M : A182M := g
  let rows (v w : A182F) : A182M := Matrix.of (fun i j => (![v, w] i) j)
  have hValue (v w : A182F) : a182_detpair v w = (rows v w).det := by
    exact (Matrix.det_fin_two (rows v w)).symm
  have hRows : rows (a182U M s) (a182U M t) = rows s t * Mᵀ := by
    ext i j
    fin_cases i
    · change (M *ᵥ WithLp.ofLp s) j = (WithLp.ofLp s ᵥ* Mᵀ) j
      exact congrFun (Matrix.vecMul_transpose M (WithLp.ofLp s)).symm j
    · change (M *ᵥ WithLp.ofLp t) j = (WithLp.ofLp t ᵥ* Mᵀ) j
      exact congrFun (Matrix.vecMul_transpose M (WithLp.ofLp t)).symm j
  have hDet : M.det = 1 := g.prop.2
  change a182_detpair (a182U M s) (a182U M t) = a182_detpair s t
  rw [hValue, hValue, hRows, Matrix.det_mul, Matrix.det_transpose, hDet, mul_one]


private abbrev A182Read (N : A182N) (W : Bool → Set A182X) :=
  ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] A182F

private abbrev A182Lift (N : A182N) {D : Type} (m : D → A182X → A182X) :=
  ∀ (d : D) (p : A182X), N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (m d p)

private abbrev A182ChartRow (N : A182N) {D : Type} (m : D → A182X → A182X)
    (t : D → A182G) (W : Bool → Set A182X) (r : A182Read N W) (L : A182Lift N m) : Prop :=
  ∀ d i p (hi : p ∈ W i) (hm : m d p ∈ W i) v,
    r i (m d p) hm (L d p v) = a182U (t d : A182M) (r i p hi v)

private theorem a182_coord_switch (T B G : A182G) (h : B = T * G * T⁻¹) (v : A182F) :
    a182U (B : A182M) (a182U (T : A182M) v) = a182U (T : A182M) (a182U (G : A182M) v) := by
  have hBT : B * T = T * G := by rw [h, mul_assoc (T * G), inv_mul_cancel, mul_one]
  calc
    _ = a182U (↑(B * T : A182G) : A182M) v := (a182U_mul (B : A182M) (T : A182M) v).symm
    _ = a182U (↑(T * G : A182G) : A182M) v := congrArg (fun a : A182G => a182U (a : A182M) v) hBT
    _ = _ := a182U_mul (T : A182M) (G : A182M) v

private theorem a182_build_native_lift
    (D : Type) (m : D → A182X → A182X) (t : D → A182G)
    (W : Bool → Set A182X) (idx : A182X → Bool)
    (g : Bool → Bool → A182X → A182G)
    (hCover : ∀ p, p ∈ W (idx p))
    (hStable : ∀ d i p, p ∈ W i → m d p ∈ W i)
    (hG : ∀ d i j p, p ∈ W i → p ∈ W j → g i j (m d p) = t d * g i j p * (t d)⁻¹)
    (N : A182N) (r : A182Read N W)
    (hNorm : ∀ i p hi v, ‖r i p hi v‖ = ‖v‖)
    (hChange : ∀ i j p hi hj v, r j p hj v = a182U (g i j p : A182M) (r i p hi v)) :
    ∃ L : A182Lift N m, A182ChartRow N m t W r L := by
  let rd (i : Bool) (p : A182X) (hp : p ∈ W i) : N.Fiber p ≃ₗᵢ[ℂ] A182F :=
    ⟨(r i p hp).toLinearEquiv, hNorm i p hp⟩
  let L : A182Lift N m := fun d p =>
    (rd (idx p) p (hCover p)).trans ((a182_model_iso (t d)).trans
      (rd (idx p) (m d p) (hStable d (idx p) p (hCover p))).symm)
  have hIdx (d : D) (p : A182X) (v : N.Fiber p) :
      r (idx p) (m d p) (hStable d (idx p) p (hCover p)) (L d p v) =
        a182U (t d : A182M) (r (idx p) p (hCover p) v) := by
    let op := rd (idx p) (m d p) (hStable d (idx p) p (hCover p))
    change op (op.symm (a182U (t d : A182M) (r (idx p) p (hCover p) v))) = _
    exact op.apply_symm_apply _
  refine ⟨L, ?_⟩
  intro d i p hi hm v
  let j := idx p
  have hj : p ∈ W j := hCover p
  have hjm : m d p ∈ W j := hStable d j p hj
  let coord := r j p hj v
  have hr : r j (m d p) hjm (L d p v) = a182U (t d : A182M) coord := hIdx d p v
  have hIn : r i p hi v = a182U (g j i p : A182M) coord := hChange j i p hj hi v
  calc
    r i (m d p) hm (L d p v) =
          a182U (g j i (m d p) : A182M) (r j (m d p) hjm (L d p v)) :=
      hChange j i (m d p) hjm hm (L d p v)
    _ = a182U (g j i (m d p) : A182M) (a182U (t d : A182M) coord) :=
      congrArg (fun u : A182F => a182U (g j i (m d p) : A182M) u) hr
    _ = a182U (t d : A182M) (a182U (g j i p : A182M) coord) :=
      a182_coord_switch (t d) (g j i (m d p)) (g j i p) (hG d j i p hj hi) coord
    _ = a182U (t d : A182M) (r i p hi v) :=
      congrArg (fun u : A182F => a182U (t d : A182M) u) hIn.symm

private theorem a182_eq_total {N : A182N} {W : Bool → Set A182X} (r : A182Read N W)
    (i : Bool) (x y : A182Tot N) (hx : x.1 ∈ W i) (hy : y.1 ∈ W i)
    (h1 : x.1 = y.1) (h2 : r i x.1 hx x.2 = r i y.1 hy y.2) : x = y := by
  rcases x with ⟨p,v⟩
  rcases y with ⟨q,w⟩
  change p = q at h1
  subst q
  have hw : v = w := (r i p hx).injective h2
  subst w
  rfl

private abbrev a182_total {N : A182N} {D : Type} {m : D → A182X → A182X}
    (L : A182Lift N m) (d : D) (z : A182Tot N) : A182Tot N := ⟨m d z.1, L d z.1 z.2⟩

private theorem a182_group_laws
    (D : Type) [Monoid D] (m : D → A182X → A182X) (t : D → A182G)
    (W : Bool → Set A182X) (idx : A182X → Bool)
    (hCover : ∀ p, p ∈ W (idx p))
    (hStable : ∀ d i p, p ∈ W i → m d p ∈ W i)
    (hM1 : ∀ p, m 1 p = p) (hMM : ∀ d d' p, m (d' * d) p = m d' (m d p))
    (hT1 : t 1 = 1) (hTT : ∀ d' d, t (d' * d) = t d' * t d)
    (N : A182N) (r : A182Read N W) (L : A182Lift N m)
    (hRow : A182ChartRow N m t W r L) :
    (∀ z, a182_total L 1 z = z) ∧
    (∀ d d' z, a182_total L (d' * d) z = a182_total L d' (a182_total L d z)) := by
  refine ⟨?_, ?_⟩
  · intro z
    let i := idx z.1
    have hi : z.1 ∈ W i := hCover z.1
    have hm := hStable (1 : D) i z.1 hi
    have hr := hRow (1 : D) i z.1 hi hm z.2
    rw [hT1] at hr
    exact a182_eq_total r i (a182_total L 1 z) z hm hi (hM1 z.1) (hr.trans (a182U_one _))
  · intro d d' z
    let i := idx z.1
    have hi : z.1 ∈ W i := hCover z.1
    have hd := hStable d i z.1 hi
    have hdd' := hStable d' i (m d z.1) hd
    have hdp := hStable (d' * d) i z.1 hi
    let U := r i z.1 hi z.2
    have hLeft := hRow (d' * d) i z.1 hi hdp z.2
    have hRight := hRow d' i (m d z.1) hd hdd' (L d z.1 z.2)
    have hMiddle := hRow d i z.1 hi hd z.2
    have hAlg : a182U (t (d' * d) : A182M) U = a182U (t d' : A182M) (a182U (t d : A182M) U) :=
      (congrArg (fun a : A182G => a182U (a : A182M) U) (hTT d' d)).trans
        (a182U_mul (t d' : A182M) (t d : A182M) U)
    have hArg := congrArg (fun v : A182F => a182U (t d' : A182M) v) hMiddle
    have hv := hLeft.trans (hAlg.trans (hArg.symm.trans hRight.symm))
    exact a182_eq_total r i (a182_total L (d' * d) z) (a182_total L d' (a182_total L d z))
      hdp hdd' (hMM d d' z.1) hv

private theorem a182_lift_determinant
    (D : Type) (m : D → A182X → A182X) (t : D → A182G)
    (W : Bool → Set A182X) (idx : A182X → Bool)
    (hCover : ∀ p, p ∈ W (idx p))
    (hStable : ∀ d i p, p ∈ W i → m d p ∈ W i)
    (N : A182N) (r : A182Read N W) (L : A182Lift N m)
    (hRow : A182ChartRow N m t W r L)
    (hDet : ∀ i p hi v w, N.determinant p ![v,w] = a182_detpair (r i p hi v) (r i p hi w)) :
    ∀ d p v w, N.determinant (m d p) ![L d p v,L d p w] = N.determinant p ![v,w] := by
  intro d p v w
  let i := idx p
  have hi : p ∈ W i := hCover p
  have hm := hStable d i p hi
  have hV := hRow d i p hi hm v
  have hW := hRow d i p hi hm w
  calc
    _ = a182_detpair (r i (m d p) hm (L d p v)) (r i (m d p) hm (L d p w)) :=
      hDet i (m d p) hm (L d p v) (L d p w)
    _ = a182_detpair (a182U (t d : A182M) (r i p hi v)) (a182U (t d : A182M) (r i p hi w)) := by
      rw [hV, hW]
    _ = a182_detpair (r i p hi v) (r i p hi w) := a182_detpair_preserve (t d) _ _
    _ = _ := (hDet i p hi v w).symm

theorem the_actual_deck_lift_preserves_the_same_native_fibers_and_determinant :
    ExpectedActualType5 := by
  dsimp only [ExpectedActualType5]
  intro ν ell _ hBaseOne hBaseMul hBaseSmooth _hFixed W indexAt g _hOpen hCover hStable hG N
    readFiber hReadNorm hReadChange hAtlas hDet
  let tau := a182tau ν ell
  let move := fun (d : A182D ν) p =>
    RoundS4CyclicGeometry.sphereRotate (2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)) p
  have hStable' (d : A182D ν) (i : Bool) (p : A182X) (h : p ∈ W i) : move d p ∈ W i :=
    (hStable d i p).mp h
  obtain ⟨_, _, _, _, _, _, _, hTau1, hTauMul, _, _⟩ :=
    OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  obtain ⟨L,hRow⟩ := a182_build_native_lift (A182D ν) move tau W indexAt g hCover hStable'
    hG N readFiber hReadNorm hReadChange
  obtain ⟨h1, hMul⟩ := a182_group_laws (A182D ν) move tau W indexAt hCover hStable'
    hBaseOne hBaseMul hTau1 hTauMul N readFiber L hRow
  have hSmooth (d : A182D ν) : ContMDiff A182IF A182IF ∞ (a182_total L d) :=
    agy182_smooth_total_of_same_atlas N W indexAt hCover (move d)
      ((a182U (tau d : A182M)).restrictScalars ℝ) (hBaseSmooth d)
      (hStable' d) readFiber (fun p v => L d p v) (hRow d) hAtlas
  exact ⟨L, hRow, h1, hMul, hSmooth, a182_lift_determinant (A182D ν) move tau W indexAt hCover
    hStable' N readFiber L hRow hDet⟩
end

open RoundS4CyclicGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding
open ASDSectors (NativeSU2Bundle SU2Model)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev Saxis := Metric.sphere (0 : E3) 1
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
private local instance : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp [E5]⟩
private abbrev I := 𝓘(ℝ,E4)
private abbrev J := 𝓡 2

private def pad (x : E3) : E5 := !₂[x 0, x 1, x 2, 0, 0]

private def padIso : E3 →ₗᵢ[ℝ] E5 where
  toFun := pad
  map_add' x y := by ext i; fin_cases i <;> simp [pad]
  map_smul' c x := by ext i; fin_cases i <;> simp [pad]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [pad, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

private def dropLinear : E5 →ₗ[ℝ] E3 where
  toFun x := !₂[x 0, x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

private abbrev drop (x : E5) := dropLinear x

private theorem drop_cont : Continuous drop := dropLinear.continuous_of_finiteDimensional

private theorem drop_pad (x : E3) : drop (pad x) = x := by
  ext j
  fin_cases j <;> simp [pad, drop, dropLinear]

private theorem pad_drop (p : S4) (hp : p ∈ axis) : pad (drop p.1) = p.1 := by
  have hp' : p.1 3 = 0 ∧ p.1 4 = 0 := hp
  ext j
  fin_cases j <;> simp [pad, drop, dropLinear, hp'.1, hp'.2]

private def padPoint (p : Saxis) : S4 :=
  ⟨pad p.1, mem_sphere_zero_iff_norm.mpr
    ((padIso.norm_map p.1).trans (mem_sphere_zero_iff_norm.mp p.2))⟩

private def standardAxis : Saxis ≃ₜ {p : S4 // p ∈ axis} where
  toFun p := ⟨padPoint p, by simp [axis, padPoint, pad]⟩
  invFun p := ⟨drop p.1.1, mem_sphere_zero_iff_norm.mpr (by
    rw [← padIso.norm_map (drop p.1.1)]
    change ‖pad (drop p.1.1)‖ = 1
    rw [pad_drop p.1 p.2]
    exact mem_sphere_zero_iff_norm.mp p.1.2)⟩
  left_inv p := Subtype.ext (drop_pad p.1)
  right_inv p := Subtype.ext (Subtype.ext (pad_drop p.1 p.2))
  continuous_toFun := by
    have hp : Continuous padPoint :=
      (padIso.continuous.comp continuous_subtype_val).subtype_mk (fun p => (padPoint p).2)
    exact hp.subtype_mk (fun p => by simp [axis, padPoint, pad])
  continuous_invFun := (drop_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem the_original_fixed_axis_is_the_actual_standard_two_sphere : ExpectedActualType0 := by
  refine ⟨standardAxis, ?_, ?_⟩
  · intro p j
    fin_cases j <;> simp [standardAxis, padPoint, pad]
  · change ContMDiff J I ∞ padPoint
    exact ContMDiff.codRestrict_sphere (n := 4)
      (padIso.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere)
      (fun p => (padPoint p).2)

private theorem normal_reads (x : E4) :
    ASDGeometry.normalProjection x 0 = x 2 ∧ ASDGeometry.normalProjection x 1 = x 3 := by
  simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normal_zero_iff (x : E4) :
    ASDGeometry.normalProjection x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have := normal_reads x
    rw [h] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · rintro ⟨h2, h3⟩
    ext j
    fin_cases j
    · exact (normal_reads x).1.trans h2
    · exact (normal_reads x).2.trans h3

private theorem axis_chartZero (x : E4) :
    chartZero x ∈ axis ↔ ASDGeometry.normalProjection x = 0 := by
  rw [normal_zero_iff]
  have h : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
  simp [axis, chartZero, chartZeroAmbient, h, div_eq_zero_iff]

private theorem axis_chartInfinity (x : E4) :
    chartInfinity x ∈ axis ↔ ASDGeometry.normalProjection x = 0 := by
  rw [normal_zero_iff]
  have h : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
  simp [axis, chartInfinity, chartInfinityAmbient, h, div_eq_zero_iff]

private theorem coord_axis {p : S4} (hp : p ∈ axis) (i : Bool) :
    let tr := if i then chartInfinityOPH else chartZeroOPH
    p ∈ tr.source → ASDGeometry.normalProjection (tr p) = 0 := by
  cases i
  · change p ∈ chartZeroOPH.source → ASDGeometry.normalProjection (chartZeroOPH p) = 0
    intro h
    have e := chartZeroOPH.left_inv h
    rw [chartZeroOPH_inverse_literal] at e
    exact (axis_chartZero (chartZeroOPH p)).mp (by rw [e]; exact hp)
  · change p ∈ chartInfinityOPH.source → ASDGeometry.normalProjection (chartInfinityOPH p) = 0
    intro h
    have e := chartInfinityOPH.left_inv h
    rw [chartInfinityOPH_inverse_literal] at e
    exact (axis_chartInfinity (chartInfinityOPH p)).mp (by rw [e]; exact hp)

theorem the_actual_axis_tangent_has_zero_normal_row_in_the_same_two_charts :
    ExpectedActualType1 := by
  dsimp only [ExpectedActualType1]
  intro eqv hCoordinates hEmb i p v hp
  let tr := if i then chartInfinityOPH else chartZeroOPH
  have hps : (eqv p).1 ∈ tr.source := by cases i <;> exact hp
  have htr : ContMDiffOn I I ∞ tr tr.source := by
    cases i
    · exact chartZeroOPH_smooth
    · exact chartInfinityOPH_smooth
  let emb : Saxis → S4 := fun q => (eqv q).1
  have hd : MDifferentiableAt I I tr (emb p) :=
    (htr.contMDiffAt (tr.open_source.mem_nhds hps)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt J I emb p := hEmb.mdifferentiableAt (by simp)
  let f : Saxis → E4 := tr ∘ emb
  have hfd : MDifferentiableAt J I f p := hd.comp p he
  have hz : (ASDGeometry.normalProjection ∘ f) =ᶠ[𝓝 p] (fun _ : Saxis => (0 : E2)) := by
    filter_upwards [hEmb.continuous.continuousAt.preimage_mem_nhds (tr.open_source.mem_nhds hps)] with q hq
    change emb q ∈ tr.source at hq
    exact coord_axis (eqv q).2 i hq
  have hD₀ : HasMFDerivAt J 𝓘(ℝ,E2) (fun _ : Saxis => (0 : E2)) p 0 :=
    hasMFDerivAt_const _ _
  have hD := congrArg (fun d : TangentSpace J p →L[ℝ] E2 => d v)
    (hD₀.congr_of_eventuallyEq_abuse hz).mfderiv
  have hl : HasMFDerivAt I 𝓘(ℝ,E2) ASDGeometry.normalProjection (f p)
      ASDGeometry.normalProjection := ASDGeometry.normalProjection.hasMFDerivAt
  have hcf : mfderiv J 𝓘(ℝ,E2) (ASDGeometry.normalProjection ∘ f) p v =
      ASDGeometry.normalProjection (mfderiv J I f p v) :=
    (mfderiv_comp_apply p hl.mdifferentiableAt hfd v).trans
      (congrArg (fun L : E4 →L[ℝ] E2 => L (mfderiv J I f p v)) hl.mfderiv)
  have hct : mfderiv J I f p v = mfderiv I I tr (emb p) (mfderiv J I emb p v) :=
    mfderiv_comp_apply p hd he v
  have hctz : ASDGeometry.normalProjection (mfderiv I I tr (emb p) (mfderiv J I emb p v)) = 0 :=
    (congrArg ASDGeometry.normalProjection hct).symm.trans (hcf.symm.trans hD)
  have hcoord : (fun q : S4 => tr q) = (fun q : S4 =>
      if i then chartInfinityOPH q else chartZeroOPH q) := by
    funext q
    cases i <;> rfl
  have hfin := congrArg (fun coord : S4 → E4 =>
    ASDGeometry.normalProjection (mfderiv I I coord (emb p) (mfderiv J I emb p v))) hcoord
  exact hfin.symm.trans hctz

theorem the_actual_axis_line_clutch_reads_the_same_inverse_clutch_on_the_reference_sphere :
    ExpectedActualType11 := by
  dsimp only [ExpectedActualType11]
  intro eqv _ _ W indexAt g _ _ R C hR hC θ hθ
  have hx : chartInfinity (R • θ.1) ∈ axis := (axis_chartInfinity _).mpr (by rw [map_smul, hθ, smul_zero])
  let y : {p : S4 // p ∈ axis} := ⟨chartInfinity (R • θ.1), hx⟩
  refine ⟨eqv.symm y, congrArg Subtype.val (eqv.apply_symm_apply y), ?_⟩
  change (g true false (eqv (eqv.symm y)).1 : Matrix2) 0 0 = _
  rw [eqv.apply_symm_apply y]
  exact congrArg (fun g : SU2 => (g : Matrix2) 0 0) (hC θ)

open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (deckGauge circleDiagonal_coe)

private abbrev gen (ν : ℕ) : DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)

private theorem deckGen (ν ell : ℕ) [NeZero ν] (hPos : 0 < 2 * ell)
    (hLess : 2 * ell < ν) :
    ∃ c : Circle,
      (actualFiniteDeckLift ν ell (gen ν) : Matrix2) = !![(c : ℂ), 0; 0, (c : ℂ)⁻¹] ∧
      (c : ℂ) ≠ (c : ℂ)⁻¹ := by
  have hν : 0 < (ν : ℝ) := by exact_mod_cast (lt_trans hPos hLess)
  have hell₀ : 0 < ell := by omega
  have hell : 0 < (ell : ℝ) := by exact_mod_cast hell₀
  have hn : 2 * (ell : ℝ) < (ν : ℝ) := by exact_mod_cast hLess
  have hπ : 0 < 2 * Real.pi := by positivity
  let t : ℝ := (ell : ℝ) * (2 * Real.pi / (ν : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t + t < 2 * Real.pi := by
    have h := mul_lt_mul_of_pos_left ((div_lt_one hν).2 hn) hπ
    calc
      t + t = (2 * Real.pi) * (2 * (ell : ℝ) / (ν : ℝ)) := by dsimp [t]; ring
      _ < (2 * Real.pi) * 1 := h
      _ = _ := mul_one _
  let c : Circle := (ASDAdjoint.deckCircle ν 1 ^ ell)⁻¹
  have hphase : Circle.exp t = c⁻¹ := by simp [t, c, ASDAdjoint.deckCircle]
  have hdistinct : (c : ℂ) ≠ (c : ℂ)⁻¹ := by
    intro he
    have hc : c = c⁻¹ := Subtype.ext (by simpa only [Circle.coe_inv] using he)
    have hp : Circle.exp (t + t) = 1 := calc
      Circle.exp (t + t) = c⁻¹ * c⁻¹ := by rw [Circle.exp_add, hphase]
      _ = c⁻¹ * c := congrArg (fun z : Circle => c⁻¹ * z) hc.symm
      _ = 1 := inv_mul_cancel _
    have ht2pos : 0 < t + t := add_pos ht ht
    have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by rw [sub_zero])
    exact (ne_of_gt ht2pos) (hinj ⟨ht2pos.le, ht2⟩ ⟨le_rfl, hπ⟩ (hp.trans Circle.exp_zero.symm))
  refine ⟨c, ?_, hdistinct⟩
  letI : Fact (1 < ν) := ⟨by omega⟩
  have hg : actualFiniteDeckLift ν ell (gen ν) = deckGauge ell (ASDAdjoint.deckCircle ν 1) := by
    unfold actualFiniteDeckLift
    change deckGauge ell (ASDAdjoint.deckCircle ν (Int.ofNat ((1 : ZMod ν).val))) = _
    rw [ZMod.val_one ν]
    rfl
  rw [hg]
  exact circleDiagonal_coe c

theorem the_actual_noncentral_deck_generator_has_its_ordered_distinct_pair : ExpectedActualType2 := by
  dsimp only [ExpectedActualType2]
  intro ν ell _ hPos hLess
  obtain ⟨c, hc, hne⟩ := deckGen ν ell hPos hLess
  change let A : Matrix2 := actualFiniteDeckLift ν ell (gen ν)
    A 0 0 ≠ A 1 1 ∧ A 0 0 * A 1 1 = 1 ∧ ‖A 0 0‖ = 1 ∧ ‖A 1 1‖ = 1 ∧ A 0 1 = 0 ∧ A 1 0 = 0
  rw [hc]
  have hn : ‖(c : ℂ)‖ = 1 := Circle.norm_coe c
  have hcn : (c : ℂ) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (by norm_num))
  change (c : ℂ) ≠ (c : ℂ)⁻¹ ∧ (c : ℂ) * (c : ℂ)⁻¹ = 1 ∧ ‖(c : ℂ)‖ = 1 ∧
    ‖(c : ℂ)⁻¹‖ = 1 ∧ (0 : ℂ) = 0 ∧ (0 : ℂ) = 0
  exact ⟨hne, mul_inv_cancel₀ hcn, hn, by rw [norm_inv, hn, inv_one], rfl, rfl⟩

private theorem diagonal_of_matrix_commute (a b : ℂ) (hne : a ≠ b) (M : Matrix2)
    (h : !![a,0;0,b] * M = M * !![a,0;0,b]) : M 0 1 = 0 ∧ M 1 0 = 0 := by
  constructor
  · have he : a * M 0 1 = M 0 1 * b := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
    have hprod : (a - b) * M 0 1 = 0 := by linear_combination he
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  · have he : b * M 1 0 = M 1 0 * a := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
    have hprod : (b - a) * M 1 0 = 0 := by linear_combination he
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne.symm)

theorem the_same_fixed_axis_clutch_commutes_and_has_its_ordered_diagonal : ExpectedActualType3 := by
  dsimp only [ExpectedActualType3]
  intro ν ell _ hOne hMul hSmooth hFixed W indexAt g hOpen hCover hStable hClutch hPos hLess
    i j p hp hi hj
  refine the_actual_original_nonscalar_deck_has_its_ordered_diagonal_centralizer
    ν ell (g i j p) hPos hLess ?_
  intro d
  have h := hClutch d i j p hi hj
  rw [hFixed p hp d] at h
  calc
    actualFiniteDeckLift ν ell d * g i j p =
      ((actualFiniteDeckLift ν ell d * g i j p) * (actualFiniteDeckLift ν ell d)⁻¹) *
        actualFiniteDeckLift ν ell d := by group
    _ = g i j p * actualFiniteDeckLift ν ell d := congrArg (fun z : SU2 => z * actualFiniteDeckLift ν ell d) h.symm

theorem the_same_axis_connection_tangent_row_is_ordered_and_diagonal :
    ExpectedActualType7 := by
  dsimp only [ExpectedActualType7]
  intro ν ell _ hOne hMul hSmooth hFixed eqv hCoord hEmb W indexAt g hOpen hCover
    aForm hEq hAnti hPos hLess i p v hp
  let emb : Saxis → S4 := fun q => (eqv q).1
  let move : DeckGroup ν → S4 → S4 := fun d q =>
    sphereRotate (2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)) q
  let d := gen ν
  have hc : move d ∘ emb = emb := funext (fun q => hFixed (emb q) (eqv q).2 d)
  have hd := (hSmooth d).mdifferentiableAt (x := emb p) (by simp)
  have he := hEmb.mdifferentiableAt (x := p) (by simp)
  have hder : mfderiv I I (move d) (emb p) (mfderiv J I emb p v) = mfderiv J I emb p v := by
    rw [← mfderiv_comp_apply p hd he v, hc]
  let A : Matrix2 := Matrix.of (fun a b => aForm i a b (emb p) (mfderiv J I emb p v))
  let D : SU2 := actualFiniteDeckLift ν ell d
  have h := hEq i (emb p) d (mfderiv J I emb p v) hp
  change Matrix.of (fun a b => aForm i a b (move d (emb p))
    (mfderiv I I (move d) (emb p) (mfderiv J I emb p v))) = (D : Matrix2) * A * (D⁻¹ : SU2) at h
  -- Rewriting the base point first would transport tangent vectors; instead use
  -- that each of these tangent fibres is definitionally the same I.modelSpace.
  have hfix : move d (emb p) = emb p := hFixed _ (eqv p).2 _
  rw [hder] at h
  have hre : Matrix.of (fun a b => aForm i a b (move d (emb p)) (mfderiv J I emb p v)) = A :=
    congrArg (fun y : S4 => Matrix.of (fun a b => aForm i a b y (mfderiv J I emb p v))) hfix
  have h : A = (D : Matrix2) * A * (D⁻¹ : SU2) := hre.symm.trans h
  have hm : (D : Matrix2) * A = A * (D : Matrix2) := by
    have hm' := congrArg (fun Z : Matrix2 => Z * (D : Matrix2)) h.symm
    rw [mul_assoc ((D : Matrix2) * A)] at hm'
    have hi : ((D⁻¹ : SU2) : Matrix2) * (D : Matrix2) = 1 := by
      exact congrArg (fun S : SU2 => (S : Matrix2)) (inv_mul_cancel D)
    simpa only [hi, mul_one] using hm'
  obtain ⟨c, hcD, hne⟩ := deckGen ν ell hPos hLess
  change (D : Matrix2) = _ at hcD
  rw [hcD] at hm
  have hzero := diagonal_of_matrix_commute _ _ hne A hm
  refine ⟨hzero.1, hzero.2, ?_⟩
  have ha : Aᴴ = -A := hAnti i (emb p) (mfderiv J I emb p v) hp
  exact congrFun (congrFun ha 0) 0

theorem the_same_axis_transition_is_the_first_unitary_scalar_on_actual_overlaps : ExpectedActualType8 := by
  dsimp only [ExpectedActualType8]
  intro ν ell _ hOne hMul hSmooth hFixed eqv _ _ W indexAt g hOpen hCover hId hMulG hStable hEq hPos hLess
  have hdiag := the_same_fixed_axis_clutch_commutes_and_has_its_ordered_diagonal ν ell
    hOne hMul hSmooth hFixed W indexAt g hOpen hCover hStable hEq hPos hLess
  refine ⟨?_, ?_, ?_⟩
  · intro i p hp
    rw [hId i (eqv p).1 hp]
    rfl
  · intro i j k p hi hj hk
    have h := congrArg (fun G : SU2 => (G : Matrix2) 0 0)
      (hMulG i j k (eqv p).1 hi hj hk)
    have hz := (hdiag j k (eqv p).1 (eqv p).2 hj hk).1
    change ((g j k (eqv p).1 : Matrix2) * (g i j (eqv p).1 : Matrix2)) 0 0 =
      (g i k (eqv p).1 : Matrix2) 0 0 at h
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, hz, zero_mul, add_zero] using h
  · intro i j p hi hj
    exact (hdiag i j (eqv p).1 (eqv p).2 hi hj).2.2
set_option backward.isDefEq.respectTransparency false in
private theorem actualNorm (U : SU2) (x : SU2Model) :
    ‖Matrix.toEuclideanLin (U : Matrix2) x‖ = ‖x‖ := by
  exact (OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.unitaryFrame U).norm_map x

theorem the_same_native_bundle_reads_its_actual_complex_chart_trivialization : ExpectedActualType4 := by
  dsimp only [ExpectedActualType4]
  intro W idx g hOpen hCover N ZR ZC hCore hCoord hBC hBR hIC hIR hFiber hTop hBundle hComplex hNorm hInner
  rcases N with @⟨V, nV, iV, rV, tower, top, fB, cB, rB, smB, hSq, det, hDetNe, hDetNorm, hDetSmooth⟩
  dsimp only at hFiber hNorm hInner ⊢
  subst V
  have hN : nV = (fun _ => inferInstanceAs (NormedAddCommGroup SU2Model)) :=
    funext (fun p => eq_of_heq (hNorm p))
  subst nV
  have hI : iV = (fun _ => inferInstanceAs (InnerProductSpace ℂ SU2Model)) :=
    funext (fun p => eq_of_heq (hInner p))
  subst iV
  let read (i : Bool) (p : S4) (hi : p ∈ W i) : ZC.Fiber p ≃L[ℂ] SU2Model :=
    (ZC.localTriv i).continuousLinearEquivAt ℂ p (by change p ∈ ZC.baseSet i; rwa [hBC])
  refine ⟨read, ?_, ?_⟩
  · intro i p hi
    rfl
  · intro i p hi z
    let x : SU2Model := z
    change ‖ZC.coordChange (ZC.indexAt p) i p x‖ = ‖x‖
    exact (congrArg (fun y : SU2Model => ‖y‖) (hCoord (ZC.indexAt p) i p x)).trans
      (actualNorm _ _)

private def axisCore {K : Type} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
    (W : Bool → Set Saxis) (idx : Saxis → Bool) (t : Bool → Bool → Saxis → ℂ)
    (hO : ∀ i, IsOpen (W i)) (hcov : ∀ p, p ∈ W (idx p))
    (hI : ∀ i p, p ∈ W i → t i i p = 1)
    (hM : ∀ i j k p, p ∈ W i → p ∈ W j → p ∈ W k → t j k p * t i j p = t i k p)
    (hS : ∀ i j, ContinuousOn (t i j) (W i ∩ W j)) : VectorBundleCore K Saxis ℂ Bool where
  baseSet := W
  isOpen_baseSet := hO
  indexAt := idx
  mem_baseSet_at := hcov
  coordChange i j p := ContinuousLinearMap.mul K ℂ (t i j p)
  coordChange_self i p hp v := by
    rw [ContinuousLinearMap.mul_apply', hI i p hp, one_mul]
  continuousOn_coordChange i j := (ContinuousLinearMap.mul K ℂ).continuous.comp_continuousOn (hS i j)
  coordChange_comp i j k p hp v := by
    simp only [ContinuousLinearMap.mul_apply', ← mul_assoc, hM i j k p hp.1.1 hp.1.2 hp.2]

theorem the_actual_ordered_axis_line_has_the_same_real_and_complex_bundle_cores :
    ExpectedActualType9 := by
  dsimp only [ExpectedActualType9]
  intro ν ell _ hOne hMul hSmooth hFixed eqv hCoord hEmb W indexAt g hOpen hCover hId hMulG hStable hEq hPos hLess hS
  obtain ⟨hi, hm, hn⟩ := the_same_axis_transition_is_the_first_unitary_scalar_on_actual_overlaps
    ν ell hOne hMul hSmooth hFixed eqv hCoord hEmb W indexAt g hOpen hCover hId hMulG hStable hEq hPos hLess
  let Wa : Bool → Set Saxis := fun i => (fun p : Saxis => (eqv p).1) ⁻¹' W i
  let idx : Saxis → Bool := fun p => indexAt (eqv p).1
  let t : Bool → Bool → Saxis → ℂ := fun i j p => (g i j (eqv p).1 : Matrix2) 0 0
  have hopen : ∀ i, IsOpen (Wa i) := fun i => (hOpen i).preimage hEmb.continuous
  have hcov : ∀ p, p ∈ Wa (idx p) := fun p => hCover (eqv p).1
  let hcont : ∀ i j, ContinuousOn (t i j) (Wa i ∩ Wa j) := fun i j => (hS i j).continuousOn
  let Zr := axisCore (K := ℝ) Wa idx t hopen hcov hi hm hcont
  let Zc := axisCore (K := ℂ) Wa idx t hopen hcov hi hm hcont
  refine ⟨Zr, Zc, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro i j p z
    rfl
  · intro i j p z
    rfl
  · refine ⟨⟨fun i j => ?_⟩⟩
    exact ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff).comp_contMDiffOn (hS i j)

private theorem coordEntry (M : Matrix2) (v : SU2Model) (i : Fin 2) :
    (Matrix.toEuclideanLin M v) i = M i 0 * v 0 + M i 1 * v 1 := by
  rw [Matrix.toLpLin_apply]
  change (M *ᵥ v.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]


private def firstProj : SU2Model →L[ℂ] SU2Model :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0)).comp
      (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 => ℂ) 0)

private theorem firstProj_first (v : SU2Model) : firstProj v 0 = v 0 := by
  change (Function.update (0 : Fin 2 → ℂ) 0 (v 0)) 0 = _
  exact Function.update_self _ _ _

private theorem firstProj_second (v : SU2Model) : firstProj v 1 = 0 := by
  change (Function.update (0 : Fin 2 → ℂ) 0 (v 0)) 1 = _
  rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rfl

private theorem firstProj_actual (v : SU2Model) :
    firstProj v = Matrix.toEuclideanLin (!![1,0;0,0] : Matrix2) v := by
  ext k
  fin_cases k
  · change firstProj v 0 = (Matrix.toEuclideanLin (!![1,0;0,0] : Matrix2) v) 0
    rw [firstProj_first, coordEntry]
    simp
  · change firstProj v 1 = (Matrix.toEuclideanLin (!![1,0;0,0] : Matrix2) v) 1
    rw [firstProj_second, coordEntry]
    simp

private theorem first_fixed_iff (v : SU2Model) : firstProj v = v ↔ v 1 = 0 := by
  constructor
  · intro h
    rw [← h, firstProj_second]
  · intro h
    ext k
    fin_cases k
    · exact firstProj_first v
    · exact (firstProj_second v).trans h.symm

private theorem firstComm (M : Matrix2) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (v : SU2Model) :
    Matrix.toEuclideanLin M (firstProj v) = firstProj (Matrix.toEuclideanLin M v) := by
  ext k
  fin_cases k
  · change ((Matrix.toEuclideanLin M) (firstProj v)) 0 = firstProj ((Matrix.toEuclideanLin M) v) 0
    rw [firstProj_first, coordEntry, coordEntry, firstProj_first, firstProj_second, h01]
    simp
  · change ((Matrix.toEuclideanLin M) (firstProj v)) 1 = firstProj ((Matrix.toEuclideanLin M) v) 1
    rw [firstProj_second, coordEntry, firstProj_first, firstProj_second, h10]
    simp

private theorem genEig_iff (a b : ℂ) (hne : a ≠ b) (v : SU2Model) :
    Matrix.toEuclideanLin (!![a,0;0,b] : Matrix2) v = a • v ↔ v 1 = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun z : SU2Model => z 1) h
    rw [coordEntry] at h1
    have h2 : b * v 1 = a * v 1 := by simpa using h1
    have h3 : (b - a) * v 1 = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne.symm)
  · intro hz
    ext k
    fin_cases k <;> rw [coordEntry] <;> simp [hz]

private abbrev moveGen (ν : ℕ) (p : S4) : S4 :=
  sphereRotate (2 * Real.pi * ((Multiplicative.toAdd (gen ν)).val : ℝ) / (ν : ℝ)) p

private theorem cast_chart {W : Bool → Set S4} {N : NativeSU2Bundle S4}
    (read : ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] SU2Model)
    (i : Bool) {p q : S4} (e : p = q) (hi : p ∈ W i) (hj : q ∈ W i)
    (v : N.Fiber p) :
    read i q hj (cast (congrArg N.Fiber e) v) = read i p hi v := by
  subst q
  rfl

theorem the_same_ordered_axis_projection_reads_the_actual_first_deck_eigenline :
    ExpectedActualType6 := by
  dsimp only [ExpectedActualType6]
  intro ν ell _ hOne hMul hSmooth hFixed W idx g hOpen hCover hStable hEq N read hNorm hCoord
    lift hLift hPos hLess
  let read0 (p : S4) := read (idx p) p (hCover p)
  let proj (p : S4) : N.Fiber p →L[ℂ] N.Fiber p :=
    (read0 p).symm.toContinuousLinearMap.comp (firstProj.comp (read0 p).toContinuousLinearMap)
  let L (p : S4) := (proj p).toLinearMap.range
  have hdiag := the_same_fixed_axis_clutch_commutes_and_has_its_ordered_diagonal
    ν ell hOne hMul hSmooth hFixed W idx g hOpen hCover hStable hEq hPos hLess
  have hr0 (p : S4) (v : N.Fiber p) : read0 p (proj p v) = firstProj (read0 p v) :=
    (read0 p).apply_symm_apply _
  have hr (i : Bool) (p : S4) (hp : p ∈ axis) (hi : p ∈ W i)
      (v : N.Fiber p) : read i p hi (proj p v) = firstProj (read i p hi v) := by
    rw [hCoord (idx p) i p (hCover p) hi (proj p v)]
    change Matrix.toEuclideanLin (g (idx p) i p : Matrix2) (read0 p (proj p v)) = _
    rw [hr0, hCoord (idx p) i p (hCover p) hi v]
    have hz := hdiag (idx p) i p hp (hCover p) hi
    exact firstComm _ hz.1 hz.2.1 _
  have hId (p : S4) (v : N.Fiber p) : proj p (proj p v) = proj p v := by
    apply (read0 p).injective
    rw [hr0, hr0]
    exact (first_fixed_iff _).2 (firstProj_second _)
  have hRange (i : Bool) (p : S4) (hp : p ∈ axis) (hi : p ∈ W i) (v : N.Fiber p) :
      v ∈ L p ↔ read i p hi v 1 = 0 := by
    constructor
    · rintro ⟨x, rfl⟩
      change read i p hi (proj p x) 1 = 0
      rw [hr i p hp hi, firstProj_second]
    · intro hz
      refine ⟨v, (read i p hi).injective ?_⟩
      change read i p hi (proj p v) = read i p hi v
      rw [hr i p hp hi]
      exact (first_fixed_iff _).2 hz
  refine ⟨fun p _ => proj p, fun p _ => L p, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨rfl, ?_, hId p⟩
    let e : ℂ →ₗ[ℂ] SU2Model := LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    have he0 (z : ℂ) : e z 0 = z := by simp [e]
    have he1 (z : ℂ) : e z 1 = 0 := by simp [e]
    let ep : ℂ →ₗ[ℂ] N.Fiber p := (read0 p).symm.toLinearEquiv.toLinearMap.comp e
    have hep (z : ℂ) : read0 p (ep z) = e z := (read0 p).apply_symm_apply _
    have hInj : Function.Injective ep := by
      intro a b hab
      rw [← he0 a, ← he0 b, ← hep a, ← hep b, hab]
    have hL : LinearMap.range ep = L p := by
      ext v
      rw [hRange (idx p) p hp (hCover p) v]
      constructor
      · rintro ⟨z, rfl⟩
        rw [hep, he1]
      · intro hv
        refine ⟨read0 p v 0, (read0 p).injective ?_⟩
        rw [hep]
        ext k
        fin_cases k
        · exact he0 _
        · exact (he1 _).trans hv.symm
    change Module.finrank ℂ (L p) = 1
    rw [← hL, LinearMap.finrank_range_of_inj hInj]
    exact Module.finrank_self ℂ
  · intro p hp hf v
    have hm : moveGen ν p ∈ W (idx p) := (hStable _ _ _).mp (hCover p)
    have h := hLift (gen ν) (idx p) p (hCover p) hm v
    obtain ⟨c, hc, hne⟩ := deckGen ν ell hPos hLess
    change read (idx p) (moveGen ν p) hm (lift (gen ν) p v) =
      Matrix.toEuclideanLin (actualFiniteDeckLift ν ell (gen ν) : Matrix2) (read0 p v) at h
    have hh := cast_chart read (idx p) hf hm (hCover p) (lift (gen ν) p v)
    -- Apply the actual chart equivalence to the physical eigenvector equation.
    rw [hRange (idx p) p hp (hCover p) v]
    constructor
    · intro hz
      apply (read0 p).injective
      rw [map_smul, hh, h, hc]
      exact (genEig_iff _ _ hne _).2 hz
    · intro hv
      have he := congrArg (read0 p) hv
      rw [map_smul, hh, h, hc] at he
      exact (genEig_iff _ _ hne _).1 he
  · intro i p hp hi v
    exact ⟨(hr i p hp hi v).trans (firstProj_actual _), hRange i p hp hi v⟩

private theorem localLineConnection {V : Saxis → Type} [∀ x : Saxis, NormedAddCommGroup (V x)]
    [∀ x : Saxis, NormedSpace ℝ (V x)]
    [TopologicalSpace (Bundle.TotalSpace ℂ V)] [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V J]
    (e : Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ V → Saxis))
    [MemTrivializationAtlas e] [e.IsLinear ℝ]
    (a : (x : Saxis) → TangentSpace J x →L[ℝ] ℂ)
    (ha : ContMDiffOn J (J.prod 𝓘(ℝ, E2 →L[ℝ] ℂ)) ∞
        (fun x : Saxis => (⟨x, a x⟩ :
          Bundle.TotalSpace (E2 →L[ℝ] ℂ) (fun x : Saxis => TangentSpace J x →L[ℝ] ℂ))) e.baseSet) :
    ∃ C : ((x : Saxis) → V x) → (x : Saxis) → TangentSpace J x →L[ℝ] V x,
      IsCovariantDerivativeOn ℂ C e.baseSet ∧
      ContMDiffCovariantDerivativeOn ℂ ∞ C e.baseSet ∧
      ∀ (σ : (x : Saxis) → V x) (x : Saxis), x ∈ e.baseSet →
        MDifferentiableAt J (J.prod 𝓘(ℝ, ℂ))
          (fun y : Saxis => (⟨y, σ y⟩ : Bundle.TotalSpace ℂ V)) x →
        ∀ u : TangentSpace J x,
          (e (⟨x, C σ x u⟩ : Bundle.TotalSpace ℂ V)).2 =
            mvfderiv J (fun y : Saxis => (e (⟨y, σ y⟩ : Bundle.TotalSpace ℂ V)).2) x u +
            a x u * (e (⟨x, σ x⟩ : Bundle.TotalSpace ℂ V)).2 := by
  classical
  let s (σ : (x : Saxis) → V x) (x : Saxis) : ℂ := (e (⟨x, σ x⟩ : Bundle.TotalSpace ℂ V)).2
  let realMul := ContinuousLinearMap.mul ℝ ℂ
  let correction (x : Saxis) (z : ℂ) : TangentSpace J x →L[ℝ] ℂ :=
    (realMul z).comp (a x)
  have correctionValue (x : Saxis) (z : ℂ) (u : TangentSpace J x) :
      correction x z u = a x u * z := mul_comm _ _
  let model (σ : (x : Saxis) → V x) (x : Saxis) : TangentSpace J x →L[ℝ] ℂ :=
    mvfderiv J (s σ) x + correction x (s σ x)
  let C (σ : (x : Saxis) → V x) (x : Saxis) : TangentSpace J x →L[ℝ] V x :=
    (e.symmL ℝ x).comp (model σ x)
  have sectionValue (σ : (x : Saxis) → V x) (x : Saxis) (hx : x ∈ e.baseSet) :
      e.continuousLinearMapAt ℝ x (σ x) = s σ x :=
    e.continuousLinearMapAt_apply_of_mem ℝ hx (σ x)
  have sectionAdd (σ τ : (x : Saxis) → V x) (x : Saxis) (hx : x ∈ e.baseSet) :
      s (σ + τ) x = s σ x + s τ x := by
    rw [← sectionValue _ x hx, ← sectionValue σ x hx, ← sectionValue τ x hx]
    exact map_add _ _ _
  have sectionSmul (g : Saxis → ℝ) (σ : (x : Saxis) → V x) (x : Saxis) (hx : x ∈ e.baseSet) :
      s (g • σ) x = g x • s σ x := by
    rw [← sectionValue _ x hx, ← sectionValue σ x hx]
    exact map_smul _ _ _
  have sectionDifferentiable (σ : (x : Saxis) → V x) (x : Saxis) (hx : x ∈ e.baseSet)
      (hσ : MDifferentiableAt J (J.prod 𝓘(ℝ, ℂ))
        (fun y : Saxis => (⟨y, σ y⟩ : Bundle.TotalSpace ℂ V)) x) :
      MDifferentiableAt J 𝓘(ℝ, ℂ) (s σ) x :=
    (e.mdifferentiableAt_section_iff J σ hx).mp hσ
  have derivativeCongr (f g : Saxis → ℂ) (x : Saxis) (h : f =ᶠ[𝓝 x] g) :
      mvfderiv J f x = mvfderiv J g x := by
    ext1 u
    have hD := h.mfderiv_eq (I := J) (I' := 𝓘(ℝ, ℂ))
    exact congrArg (fun (L : TangentSpace J x →L[ℝ] ℂ) => L u) hD
  have realSmulMul (v z : ℂ) (r : ℝ) : v * (r • z) = r • (v * z) := mul_smul_comm _ _ _
  refine ⟨C, ?_, ?_, ?_⟩
  · constructor
    · intro σ τ x hσ hτ hx
      have near : s (σ + τ) =ᶠ[𝓝 x] s σ + s τ :=
        Filter.eventuallyEq_of_mem (e.open_baseSet.mem_nhds hx) (fun y hy => sectionAdd σ τ y hy)
      have dAdd := mvfderiv_add (sectionDifferentiable σ x hx hσ) (sectionDifferentiable τ x hx hτ)
      ext1 u
      simp only [C, model, ContinuousLinearMap.comp_apply, _root_.add_apply,
        derivativeCongr _ _ x near, dAdd, sectionAdd σ τ x hx, correctionValue, map_add]
      rw [mul_add, map_add]
      ac_rfl
    · intro σ g x hσ hg hx
      have near : s (g • σ) =ᶠ[𝓝 x] g • s σ :=
        Filter.eventuallyEq_of_mem (e.open_baseSet.mem_nhds hx) (fun y hy => sectionSmul g σ y hy)
      have dSmul := mvfderiv_smul hg (sectionDifferentiable σ x hx hσ)
      have inverseValue : e.symmL ℝ x (s σ x) = σ x := by
        rw [← sectionValue σ x hx, e.symmL_continuousLinearMapAt hx]
      ext1 u
      simp only [C, model, ContinuousLinearMap.comp_apply, _root_.add_apply,
        derivativeCongr _ _ x near, dSmul, sectionSmul g σ x hx, correctionValue, realSmulMul,
        _root_.smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
        inverseValue, smul_add]
      exact add_right_comm _ _ _
  · constructor
    intro σ hσ x₀ hx₀
    let t := trivializationAt E2 (TangentSpace J : Saxis → Type) x₀
    let liftTangent (y : Saxis) : E2 →L[ℝ] TangentSpace J y := t.symmL ℝ y
    have hs : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (s σ) x₀ :=
      (e.contMDiffAt_section_iff hx₀).mp (hσ.contMDiffAt (e.open_baseSet.mem_nhds hx₀))
    have hD : ContMDiffAt J 𝓘(ℝ, E2 →L[ℝ] ℂ) ∞
        (fun y => (mvfderiv J (s σ) y).comp (liftTangent y)) x₀ := by
      have hDerivCoord := hs.mfderiv_const (m := (∞ : ℕ∞ω)) (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) from le_rfl)
      refine hDerivCoord.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      change (mfderiv J 𝓘(ℝ, ℂ) (s σ) y).comp (liftTangent y) = _
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
        TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.one_def, liftTangent, t]
      ext1 u
      rfl
    have haCoord : ContMDiffAt J 𝓘(ℝ, E2 →L[ℝ] ℂ) ∞
        (fun y => (a y).comp (liftTangent y)) x₀ := by
      have hy := ha.contMDiffAt (e.open_baseSet.mem_nhds hx₀)
      rw [contMDiffAt_section] at hy
      refine hy.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      change (a y).comp (liftTangent y) =
        ((trivializationAt ℂ (Bundle.Trivial Saxis ℂ) x₀).continuousLinearMapAt ℝ y).comp
          ((a y).comp (liftTangent y))
      simp only [Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
    have hCorr : ContMDiffAt J 𝓘(ℝ, E2 →L[ℝ] ℂ) ∞
        (fun y => (correction y (s σ y)).comp (liftTangent y)) x₀ :=
      (realMul.contMDiffAt.comp x₀ hs).clm_comp haCoord
    let homChart := t.continuousLinearMap (RingHom.id ℝ) e
    have hHom : x₀ ∈ homChart.baseSet :=
      ⟨mem_baseSet_trivializationAt E2 (TangentSpace J) x₀, hx₀⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (homChart.contMDiffAt_section_iff hHom).mpr
    refine (hD.add hCorr).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    change ((t.continuousLinearMap (RingHom.id ℝ) e)
      (⟨y, C σ y⟩ : Bundle.TotalSpace (E2 →L[ℝ] ℂ)
        (fun p : Saxis => TangentSpace J p →L[ℝ] V p))).2 = _
    rw [Bundle.Trivialization.continuousLinearMap_apply]
    ext1 u
    simp only [C, model, ContinuousLinearMap.comp_apply, _root_.add_apply,
      e.continuousLinearMapAt_symmL hy, liftTangent, Pi.add_apply]
  · intro σ x hx _ u
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx]
    change e.continuousLinearMapAt ℝ x (e.symmL ℝ x (model σ x u)) = _
    rw [e.continuousLinearMapAt_symmL hx]
    change mvfderiv J (s σ) x u + correction x (s σ x) u = _
    rw [correctionValue]


private theorem glueLineConnections {V : Saxis → Type} [∀ x : Saxis, NormedAddCommGroup (V x)]
    [∀ x : Saxis, NormedSpace ℝ (V x)] [TopologicalSpace (Bundle.TotalSpace ℂ V)]
    [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V J]
    (U : Bool → Set Saxis) (indexAt : Saxis → Bool)
    (C : Bool → ((x : Saxis) → V x) → (x : Saxis) → TangentSpace J x →L[ℝ] V x)
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x, x ∈ U (indexAt x))
    (hCov : ∀ i, IsCovariantDerivativeOn ℂ (C i) (U i))
    (hSmooth : ∀ i, ContMDiffCovariantDerivativeOn ℂ ∞ (C i) (U i))
    (hOverlap : ∀ (i j : Bool) (σ : (x : Saxis) → V x) (x : Saxis), x ∈ U i → x ∈ U j →
      MDifferentiableAt J (J.prod 𝓘(ℝ, ℂ)) (fun q : Saxis => (⟨q, σ q⟩ : Bundle.TotalSpace ℂ V)) x →
      C i σ x = C j σ x) :
    ∃ A : CovariantDerivative J ℂ V, CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
      ∀ (i : Bool) (σ : (x : Saxis) → V x) (x : Saxis), x ∈ U i →
        MDifferentiableAt J (J.prod 𝓘(ℝ, ℂ)) (fun q : Saxis => (⟨q, σ q⟩ : Bundle.TotalSpace ℂ V)) x →
        A σ x = C i σ x := by
  classical
  let bundleSection (σ : (x : Saxis) → V x) (x : Saxis) : Bundle.TotalSpace ℂ V :=
    ⟨x, σ x⟩
  let differentiable (σ : (x : Saxis) → V x) (x : Saxis) : Prop :=
    MDifferentiableAt J (J.prod 𝓘(ℝ, ℂ)) (bundleSection σ) x
  -- A common totalized value is needed only when the input germ has no derivative.
  let normalized (i : Bool) (σ : (x : Saxis) → V x) (x : Saxis) :
      TangentSpace J x →L[ℝ] V x := if differentiable σ x then C i σ x else 0
  have normalizedOverlap (i j : Bool) (σ : (x : Saxis) → V x) (x : Saxis)
      (hxi : x ∈ U i) (hxj : x ∈ U j) : normalized i σ x = normalized j σ x := by
    by_cases hd : differentiable σ x
    · simpa only [normalized, if_pos hd] using hOverlap i j σ x hxi hxj hd
    · simp only [normalized, if_neg hd]
  let glued (σ : (x : Saxis) → V x) (x : Saxis) : TangentSpace J x →L[ℝ] V x :=
    normalized (indexAt x) σ x
  have gluedValue (i : Bool) (σ : (x : Saxis) → V x) (x : Saxis)
      (hx : x ∈ U i) (hd : differentiable σ x) : glued σ x = C i σ x :=
    (normalizedOverlap (indexAt x) i σ x (hCover x) hx).trans (if_pos hd)
  have localLaw (i : Bool) : IsCovariantDerivativeOn ℂ glued (U i) := by
    constructor
    · intro σ τ x hσ hτ hx
      have hSum : differentiable (σ + τ) x := mdifferentiableAt_add_section hσ hτ
      rw [gluedValue i (σ + τ) x hx hSum, gluedValue i σ x hx hσ, gluedValue i τ x hx hτ]
      exact (hCov i).add hσ hτ hx
    · intro σ g x hσ hg hx
      have hProduct : differentiable (g • σ) x := hg.smul_section hσ
      rw [gluedValue i (g • σ) x hx hProduct, gluedValue i σ x hx hσ]
      exact (hCov i).leibniz hσ hg hx
  have covers : (⋃ i, U i) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨indexAt x, hCover x⟩
  let A : CovariantDerivative J ℂ V :=
    CovariantDerivative.ofIsCovariantDerivativeOnOfOpenCover localLaw covers
  refine ⟨A, ?_, ?_⟩
  · constructor
    constructor
    intro σ hσ
    have globalSmooth : ContMDiff J (J.prod 𝓘(ℝ, ℂ)) ∞ (bundleSection σ) :=
      contMDiffOn_univ.mp hσ
    have globalDifferentiable (q : Saxis) : differentiable σ q :=
      globalSmooth.mdifferentiableAt (by simp)
    intro x _
    let i := indexAt x
    have localSmooth := (hSmooth i).contMDiff (σ := σ) (hσ.mono (Set.subset_univ (U i)))
    have neighborhood : U i ∈ 𝓝 x := (hOpen i).mem_nhds (hCover x)
    let homSection
        (B : ((q : Saxis) → V q) → (q : Saxis) → TangentSpace J q →L[ℝ] V q) (q : Saxis) :
        Bundle.TotalSpace (E2 →L[ℝ] ℂ) (fun p : Saxis => TangentSpace J p →L[ℝ] V p) :=
      ⟨q, B σ q⟩
    have agreesNear : homSection glued =ᶠ[𝓝 x] homSection (C i) :=
      Filter.eventuallyEq_of_mem neighborhood fun q hq =>
        congrArg (fun a => (⟨q, a⟩ : Bundle.TotalSpace (E2 →L[ℝ] ℂ)
          (fun p : Saxis => TangentSpace J p →L[ℝ] V p)))
          (gluedValue i σ q hq (globalDifferentiable q))
    exact ((localSmooth.contMDiffAt neighborhood).congr_of_eventuallyEq agreesNear).contMDiffWithinAt
  · intro i σ x hx hd
    exact gluedValue i σ x hx hd


theorem the_same_ordered_axis_connection_uses_the_first_coefficient_of_the_actual_native_form :
    ExpectedActualType10 := by
  dsimp only [ExpectedActualType10]
  intro eqv _ hEmb W indexAt g hOpen hCover Z sm hBase hIndex hChange aForm hCS hTran
  letI : Z.IsContMDiff J ∞ := sm
  letI : ∀ p : Saxis, NormedAddCommGroup (Z.Fiber p) :=
    fun _ => inferInstanceAs (NormedAddCommGroup ℂ)
  letI : ∀ p : Saxis, NormedSpace ℝ (Z.Fiber p) :=
    fun _ => inferInstanceAs (NormedSpace ℝ ℂ)
  let emb : Saxis → S4 := fun p => (eqv p).1
  let t (i j : Bool) (p : Saxis) := (g i j (emb p) : Matrix2) 0 0
  let a (i : Bool) (p : Saxis) := (aForm i 0 0 (emb p)).comp (mfderiv J I emb p)
  let read (i : Bool) (x : Saxis) (v : Z.Fiber x) : ℂ :=
    ((Z.localTriv i) (⟨x, v⟩ : Z.TotalSpace)).2
  let coord (i : Bool) (σ : (x : Saxis) → Z.Fiber x) : Saxis → ℂ := fun x => read i x (σ x)
  have chartAtlas (i : Bool) : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  have localConnection (i : Bool) :=
    let _ : MemTrivializationAtlas (Z.localTriv i) := chartAtlas i
    localLineConnection (Z.localTriv i) (a i)
      (show ContMDiffOn J (J.prod 𝓘(ℝ, E2 →L[ℝ] ℂ)) ∞
        (fun p : Saxis => (⟨p, a i p⟩ : Bundle.TotalSpace (E2 →L[ℝ] ℂ)
          (fun p : Saxis => TangentSpace J p →L[ℝ] ℂ))) (Z.baseSet i) by rw [hBase]; exact hCS i)
  let C (i : Bool) : ((x : Saxis) → Z.Fiber x) → (x : Saxis) → TangentSpace J x →L[ℝ] Z.Fiber x :=
    Classical.choose (localConnection i)
  have hCov (i : Bool) : IsCovariantDerivativeOn ℂ (C i) (Z.baseSet i) :=
    (Classical.choose_spec (localConnection i)).1
  have hSmooth (i : Bool) : ContMDiffCovariantDerivativeOn ℂ ∞ (C i) (Z.baseSet i) :=
    (Classical.choose_spec (localConnection i)).2.1
  have hValue (i : Bool) (σ : (x : Saxis) → Z.Fiber x) (x : Saxis) (hx : x ∈ Z.baseSet i)
      (hσ : MDifferentiableAt J (J.prod 𝓘(ℝ, ℂ))
        (fun y : Saxis => (⟨y, σ y⟩ : Z.TotalSpace)) x) (w : TangentSpace J x) :
      read i x (C i σ x w) =
        mvfderiv J (coord i σ) x w + a i x w * coord i σ x :=
    (Classical.choose_spec (localConnection i)).2.2 σ x hx hσ w
  have hCoord (i j : Bool) (x : Saxis) (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j)
      (z : Z.Fiber x) : read i x z = t j i x * read j x z := by
    let v : ℂ := z
    change Z.coordChange (Z.indexAt x) i x v =
      t j i x * (Z.coordChange (Z.indexAt x) j x v)
    calc
      _ = Z.coordChange j i x (Z.coordChange (Z.indexAt x) j x v) :=
        (Z.coordChange_comp (Z.indexAt x) j i x ⟨⟨Z.mem_baseSet_at x, hj⟩, hi⟩ v).symm
      _ = _ := hChange j i x _
  have hAgree (i j : Bool) (σ : (x : Saxis) → Z.Fiber x) (x : Saxis)
      (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j)
      (hσ : MDifferentiableAt J (J.prod 𝓘(ℝ, ℂ))
        (fun y : Saxis => (⟨y, σ y⟩ : Z.TotalSpace)) x) : C i σ x = C j σ x := by
    let _ : MemTrivializationAtlas (Z.localTriv j) := chartAtlas j
    have hop := (Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)
    have hnear := hop.mem_nhds (show x ∈ Z.baseSet i ∩ Z.baseSet j from ⟨hi,hj⟩)
    have htr : ContMDiffOn J 𝓘(ℝ,ℂ) ∞ (t j i) (Z.baseSet i ∩ Z.baseSet j) := by
      have hh := (Z.contMDiffOn_coordChange (n := (∞ : ℕ∞ω)) J j i).clm_apply (contMDiffOn_const (c := (1 : ℂ)))
      rw [Set.inter_comm] at hh
      exact hh.congr (fun y _ => by rw [hChange, mul_one])
    have ht := (htr.contMDiffAt hnear).mdifferentiableAt (by simp)
    have hs : MDifferentiableAt J 𝓘(ℝ,ℂ) (coord j σ) x :=
      ((Z.localTriv j).mdifferentiableAt_section_iff J σ hj).mp hσ
    have hr : coord i σ =ᶠ[𝓝 x] (t j i) * coord j σ := by
      filter_upwards [hnear] with y hy
      exact hCoord i j y hy.1 hy.2 (σ y)
    have hG : ∀ w : TangentSpace J x, mvfderiv J (t j i) x w = t j i x * a j x w - a i x w * t j i x :=
      fun w => hTran i j x w (by simpa only [congrFun hBase i] using hi)
        (by simpa only [congrFun hBase j] using hj)
    have hd : mvfderiv J (coord i σ) x = mvfderiv J ((t j i) * coord j σ) x := by
      ext1 w
      exact congrArg (fun (L : TangentSpace J x →L[ℝ] ℂ) => L w)
        (hr.mfderiv_eq (I := J) (I' := 𝓘(ℝ,ℂ)))
    have hProd : mvfderiv J ((t j i) * coord j σ) x =
        t j i x • mvfderiv J (coord j σ) x + coord j σ x • mvfderiv J (t j i) x :=
      (ht.hasMFDerivAt.mul hs.hasMFDerivAt).mfderiv
    apply ContinuousLinearMap.ext
    intro w
    have hcv : coord i σ x = t j i x * coord j σ x := hCoord i j x hi hj (σ x)
    have hR : read i x (C i σ x w) = read i x (C j σ x w) := by
      rw [hValue i σ x hi hσ, hCoord i j x hi hj (C j σ x w), hValue j σ x hj hσ,
        hd, hProd, hcv]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [hG]
      ring
    calc
      _ = (Z.localTriv i).symm x (read i x (C i σ x w)) :=
        ((Z.localTriv i).symm_apply_apply_mk hi (C i σ x w)).symm
      _ = (Z.localTriv i).symm x (read i x (C j σ x w)) := congrArg _ hR
      _ = _ := (Z.localTriv i).symm_apply_apply_mk hi _
  obtain ⟨Cglobal, hGlobal, hLocal⟩ :=
    glueLineConnections Z.baseSet Z.indexAt C Z.isOpen_baseSet Z.mem_baseSet_at hCov hSmooth hAgree
  refine ⟨Cglobal, hGlobal, ?_⟩
  intro i σ x hx hσ w
  have hx' : x ∈ Z.baseSet i := by
    rw [congrFun hBase i]
    exact hx
  exact (congrArg (fun L : TangentSpace J x →L[ℝ] Z.Fiber x => read i x (L w))
    (hLocal i σ x hx' hσ)).trans (hValue i σ x hx' hσ w)

end KnotHolonomy.ProofExecution20261113.OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection
