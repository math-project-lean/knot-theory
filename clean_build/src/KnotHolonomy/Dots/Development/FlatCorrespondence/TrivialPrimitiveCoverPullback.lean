import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCorrectionSection

/-! An actual primitive on a source space gives a genuine continuous lift to
the existing correction covering. Native covering uniqueness identifies its
additive increments, retaining the exact correction-cover sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Filter Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance pullbackPrimitiveSu2Module : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2) (q : ι → X → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : E → X) (σ : E → su2)

/-- The actual difference from the existing preferred local primitive. -/
def trivialPrimitiveCoverPullback (x : E) : (adjointPrimitiveCore C p ρ q hshift).TotalSpace :=
  ⟨f x, ⟨σ x - q (C.indexAt (f x)) (f x)⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem trivialPrimitiveCoverPullback_chart (hρ : ρ = 1) (i : ι) (x : E) :
    (((adjointPrimitiveCore C p ρ q hshift).localTriv i
      (trivialPrimitiveCoverPullback C p ρ q hshift f σ x)).2).value = σ x - q i (f x) := by
  change adjointLinear (ρ _) (σ x - q (C.indexAt (f x)) (f x)) -
    (q i (f x) - adjointLinear (ρ _) (q (C.indexAt (f x)) (f x))) = _
  have hg (g : FundamentalGroup X b) : ρ g = 1 := by rw [hρ]; rfl
  rw [hg, adjointLinear_one]
  change (σ x - q (C.indexAt (f x)) (f x)) -
    (q i (f x) - q (C.indexAt (f x)) (f x)) = _
  abel

/-- Actual equality of local derivatives proves continuity into the discrete
covering topology; pointwise fiber coordinates are never assumed continuous. -/
theorem trivialPrimitiveCoverPullback_continuous (hρ : ρ = 1) (hf : Continuous f)
    (hσ : Differentiable ℝ σ)
    (hq : ∀ i x, f x ∈ C.baseSet i → DifferentiableAt ℝ (fun y => q i (f y)) x)
    (hd : ∀ i x, f x ∈ C.baseSet i → fderiv ℝ σ x = fderiv ℝ (fun y => q i (f y)) x) :
    Continuous (trivialPrimitiveCoverPullback C p ρ q hshift f σ) := by
  apply continuous_discreteCurve_of_local_germs (adjointPrimitiveCore C p ρ q hshift)
  · exact hf
  · intro x i hx
    have ho := (C.isOpen_baseSet i).preimage hf
    have hconst := primitiveDifference_locallyConstant ho σ (fun y => q i (f y))
      hσ.differentiableOn (fun y hy => (hq i y hy).differentiableWithinAt) (hd i)
    have hg := locallyConstant_open_germ ho (fun y => σ y - q i (f y)) hconst hx
    filter_upwards [hg] with y hy
    apply DiscretePrimitiveFiber.ext
    rw [trivialPrimitiveCoverPullback_chart C p ρ q hshift f σ hρ,
      trivialPrimitiveCoverPullback_chart C p ρ q hshift f σ hρ]
    exact hy

/-- A genuine source primitive determines the exact monodromy increment along
an actual projected loop. The positive sign follows from the actual lift. -/
theorem trivialPrimitiveCoverPullback_loop_increment (hρ : ρ = 1)
    (hlift : Continuous (trivialPrimitiveCoverPullback C p ρ q hshift f σ))
    {a z : E} (δ : Path a z) (γ : Path (f a) (f a))
    (hγ : ∀ t, γ t = f (δ t)) :
    primitiveMonodromy C p ρ q hshift (Path.Homotopic.Quotient.mk γ) 0 = σ z - σ a := by
  let A := adjointPrimitiveCore C p ρ q hshift
  have hfz : f z = f a := by simpa only [δ.target, γ.target] using (hγ 1).symm
  let v := σ a - q (C.indexAt (f a)) (f a)
  have hl := discretePathLift_unique A γ v
    (fun t => trivialPrimitiveCoverPullback C p ρ q hshift f σ (δ t))
    (hlift.comp δ.continuous) (fun t => (hγ t).symm) (by rw [δ.source]; rfl)
  have he := congrArg (discreteBundleValue A) (congrFun hl 1)
  have hm : primitiveMonodromy C p ρ q hshift (Path.Homotopic.Quotient.mk γ) v =
      σ z - q (C.indexAt (f a)) (f a) := by
    rw [primitiveMonodromy, discreteMonodromyValue_path]
    simpa only [trivialPrimitiveCoverPullback, discreteBundleValue, δ.target, hfz] using he.symm
  rw [primitiveMonodromy_affine] at hm
  have ht : representationTransport ρ (bundlePathFrame C p) (Path.Homotopic.Quotient.mk γ) = 1 := by
    unfold representationTransport
    rw [hρ]
    rfl
  rw [ht, adjointLinear_one] at hm
  change (σ a - q (C.indexAt (f a)) (f a)) +
    primitiveMonodromy C p ρ q hshift (Path.Homotopic.Quotient.mk γ) 0 =
      σ z - q (C.indexAt (f a)) (f a) at hm
  calc
    primitiveMonodromy C p ρ q hshift (Path.Homotopic.Quotient.mk γ) 0 =
      (σ z - q (C.indexAt (f a)) (f a)) -
        (σ a - q (C.indexAt (f a)) (f a)) := eq_sub_of_add_eq' hm
    _ = σ z - σ a := by abel

/-- At the literal trivial representation, based whiskers do not change the
actual additive primitive increment. This is proved for the existing covering
monodromy, not inferred from exponential holonomy. -/
theorem trivialPrimitiveMonodromy_whisker (hρ : ρ = 1) {x : X}
    (η : Path.Homotopic.Quotient b x) (γ : FundamentalGroup X x) :
    primitiveMonodromy C p ρ q hshift ((η.trans γ).trans η.symm) 0 =
      primitiveMonodromy C p ρ q hshift γ 0 := by
  have hlin {a z : X} (δ : Path.Homotopic.Quotient a z) (v : su2) :
      primitiveMonodromy C p ρ q hshift δ v = v + primitiveMonodromy C p ρ q hshift δ 0 := by
    rw [primitiveMonodromy_affine]
    have ht : representationTransport ρ (bundlePathFrame C p) δ = 1 := by
      unfold representationTransport
      rw [hρ]
      rfl
    rw [ht, adjointLinear_one]
    rfl
  have hc : primitiveMonodromy C p ρ q hshift η 0 +
      primitiveMonodromy C p ρ q hshift η.symm 0 = 0 := by
    rw [← hlin η.symm]
    change discreteMonodromyValue (adjointPrimitiveCore C p ρ q hshift) η.symm
      (discreteMonodromyValue (adjointPrimitiveCore C p ρ q hshift) η 0) = 0
    rw [← discreteMonodromyValue_trans, Path.Homotopic.Quotient.trans_symm,
      discreteMonodromyValue_refl]
  change discreteMonodromyValue (adjointPrimitiveCore C p ρ q hshift) ((η.trans γ).trans η.symm) 0 = _
  rw [discreteMonodromyValue_trans, discreteMonodromyValue_trans]
  change primitiveMonodromy C p ρ q hshift η.symm
    (primitiveMonodromy C p ρ q hshift γ (primitiveMonodromy C p ρ q hshift η 0)) = _
  rw [hlin, hlin]
  calc
    (primitiveMonodromy C p ρ q hshift η 0 + primitiveMonodromy C p ρ q hshift γ 0) +
        primitiveMonodromy C p ρ q hshift η.symm 0 =
      (primitiveMonodromy C p ρ q hshift η 0 + primitiveMonodromy C p ρ q hshift η.symm 0) +
        primitiveMonodromy C p ρ q hshift γ 0 := by abel
    _ = primitiveMonodromy C p ρ q hshift γ 0 := by rw [hc, zero_add]

end KnotHolonomy.Dots.Development.FlatCorrespondence
