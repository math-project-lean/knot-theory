import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianFirstOrder

/-! Exact finite physical-basis expansion of the original native Hessian.
Every scalar coefficient and its derivative comes from the original smooth
field. No graph admission or regularity hypothesis on a maximal input occurs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle Module
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SU2HilbertTrace
open SphereIntegration GaugeGeometry ManifoldConnections SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection

private def expansionCoordinates (K : Representative) (nu : ℝ) (z₀ : Circle) :
    SmoothExtended K →ₗ[ℝ] (Complement K → RealForm) where
  toFun u := fieldCoordinates K nu z₀ (smoothNativeField K u)
  map_add' := smoothCoordinates_add K nu z₀
  map_smul' := smoothCoordinates_smul K nu z₀

private theorem expansionCoordinates_injective (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) :
    Function.Injective (expansionCoordinates K nu z₀) := by
  intro u v h
  have hp : ∀ p, smoothNativeField K u p = smoothNativeField K v p := by
    intro p
    have he := congrArg (fiberReconstruct K nu z₀ p) (congrFun h p)
    change fiberReconstruct K nu z₀ p (fiberCoordinates K nu z₀ p (smoothNativeField K u p)) =
      fiberReconstruct K nu z₀ p (fiberCoordinates K nu z₀ p (smoothNativeField K v p)) at he
    simpa only [fiberReconstruct_coordinates K hnu] using he
  apply Prod.ext
  · ext p
    exact congrArg Prod.fst (hp p)
  · ext p w
    exact congrArg (fun q : ExtendedFiber K p => q.2 w) (hp p)

private theorem expansionCoordinates_sum (K : Representative) (nu : ℝ)
    (z₀ : Circle) {ι : Type*} (s : Finset ι) (f : ι → SmoothExtended K)
    (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (∑ i ∈ s, f i)) p =
      ∑ i ∈ s, fieldCoordinates K nu z₀ (smoothNativeField K (f i)) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, smoothCoordinates_zero, Pi.zero_apply]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, smoothCoordinates_add, Pi.add_apply, ih]

/-- Actual scalar coordinates of an original smooth field in a finite real basis. -/
def nativeBasisScalar (K : Representative) (nu : ℝ) (z₀ : Circle)
    {ι : Type*} (b : Basis ι ℝ RealForm) (u : SmoothExtended K) (i : ι) :
    Complement K → ℝ :=
  fun p => b.coord i (fieldCoordinates K nu z₀ (smoothNativeField K u) p)

theorem nativeBasisScalar_contMDiff (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {ι : Type*} (b : Basis ι ℝ RealForm)
    (u : SmoothExtended K) (i : ι) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (nativeBasisScalar K nu z₀ b u i) :=
  (b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp
    (nativeSmoothCoordinates_contMDiff K hnu z₀ u)

/-- The same original field, exactly reconstructed as a finite scalar sum of
constant physical fields. This is an equality in the original smooth carrier. -/
theorem nativeSmooth_basis_expansion (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ RealForm) (u : SmoothExtended K) :
    (∑ i, smoothExtendedMultiply K (nativeBasisScalar K nu z₀ b u i)
      (nativeBasisScalar_contMDiff K hnu z₀ b u i)
      (nativeConstantCoefficients K hnu z₀ (b i))) = u := by
  classical
  apply expansionCoordinates_injective K hnu z₀
  funext p
  change fieldCoordinates K nu z₀ (smoothNativeField K _) p =
    fieldCoordinates K nu z₀ (smoothNativeField K u) p
  rw [expansionCoordinates_sum]
  simp only [smoothExtendedMultiply_coordinates, nativeConstantCoefficients_coordinates]
  exact b.sum_repr (fieldCoordinates K nu z₀ (smoothNativeField K u) p)

/-- Exact finite-basis physical formula, obtained by linearity and the proved
scalar Leibniz rule of the actual original Hessian. -/
theorem nativeHessian_basis_coordinates (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ RealForm) (u : SmoothExtended K)
    (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u)) p =
      ∑ i, (nativeBasisScalar K nu z₀ b u i p •
        nativeHessianZerothCoefficient K hnu z₀ A hA hreg p (b i) +
        cliffordVector (patchedConeCovectorL2Coordinates K nu z₀ p
          (mvfderiv (𝓡 3) (nativeBasisScalar K nu z₀ b u i) p)) (b i)) := by
  classical
  let f : ι → SmoothExtended K := fun i =>
    smoothExtendedMultiply K (nativeBasisScalar K nu z₀ b u i)
      (nativeBasisScalar_contMDiff K hnu z₀ b u i)
      (nativeConstantCoefficients K hnu z₀ (b i))
  have he : (∑ i, f i) = u := nativeSmooth_basis_expansion K hnu z₀ b u
  calc
    _ = fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu z₀ A hA hreg (∑ i, f i))) p :=
      congrArg (fun v => fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu z₀ A hA hreg v)) p) he.symm
    _ = ∑ i, fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu z₀ A hA hreg (f i))) p := by
      let B : SmoothExtended K →ₗ[ℝ] SmoothExtended K :=
        nativeConeExtendedHessian K hnu z₀ A hA hreg
      have hsum (s : Finset ι) : B (∑ i ∈ s, f i) = ∑ i ∈ s, B (f i) := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using B.map_zero
        | @insert i s hi ih =>
          simp only [Finset.sum_insert hi, B.map_add, ih]
      have hs : B (∑ i, f i) = ∑ i, B (f i) := hsum Finset.univ
      change fieldCoordinates K nu z₀ (smoothNativeField K (B (∑ i, f i))) p = _
      rw [hs, expansionCoordinates_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact nativeHessian_constant_scalar_coordinates K hnu z₀ A hA hreg
        (nativeBasisScalar K nu z₀ b u i)
        (nativeBasisScalar_contMDiff K hnu z₀ b u i) (b i) p

/-- Differentiating a true basis scalar is precisely applying the same real
coordinate functional to the derivative of the actual physical field. -/
theorem nativeBasisScalar_mvfderiv (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {ι : Type*} (b : Basis ι ℝ RealForm)
    (u : SmoothExtended K) (i : ι) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (nativeBasisScalar K nu z₀ b u i) p v =
      b.coord i (mvfderiv (𝓡 3)
        (fieldCoordinates K nu z₀ (smoothNativeField K u)) p v) := by
  let L := (b.coord i).toContinuousLinearMap
  change mvfderiv (𝓡 3) (L ∘ fieldCoordinates K nu z₀ (smoothNativeField K u)) p v = _
  rw [mvfderiv_comp p L.differentiableAt.mdifferentiableAt
    ((nativeSmoothCoordinates_contMDiff K hnu z₀ u).mdifferentiable (by simp) p),
    mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

end KnotHolonomy.Dots.Development.FixedConeBridge
