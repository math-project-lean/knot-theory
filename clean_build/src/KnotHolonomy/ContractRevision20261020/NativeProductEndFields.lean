import KnotHolonomy.ContractRevision20261020.NativeProductEndInverse
import KnotHolonomy.ContractRevision20261020.NativeProductVectorField

/-! Genuine physical vector fields coming from the actual original
product end. Their values, smoothness and Lie brackets use the actual
point map and its actual inverse. A real smooth bump supplies global
physical tests with the same germs for the original Cartan formula. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndFields
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeProductEndInverse NativeProductEndSmoothOneForm NativeProductEndElectricForm
open NativeEndParameterGeometry NativeProductVectorField NativeCovariantCalculus PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The literal left lift of an actual boundary vector field is a
genuine smooth vector field on the actual product end source. -/
theorem nativeProductEndLeftLift_contMDiff (side : Bool)
    (X : (x : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3)
        (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))))) :
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime =>
        (⟨p,(X p.1,0)⟩ : TangentBundle Completion.ambientEndModel _)) := by
  have h0 : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞
      (fun t : Completion.PositiveTime =>
        (⟨t,(0 : TangentSpace 𝓘(ℝ,ℝ) t)⟩ : TangentBundle 𝓘(ℝ,ℝ) Completion.PositiveTime)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,ℝ))
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))).comp
    ((hX.comp contMDiff_fst).prodMk (h0.comp contMDiff_snd))

/-- The actual pushforward is the pullback by the proved physical
inverse; its totalization is used only on the original end. -/
def nativeProductEndPushforward (side : Bool) (anchor : physicalEndOpen G side)
    (V : (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) →
        TangentSpace Completion.ambientEndModel p)
    (q : ASDGeometry.Complement G) : TangentSpace (𝓡 4) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact _root_.VectorField.mpullback (𝓡 4) Completion.ambientEndModel
    (nativeProductEndParameter G side anchor) V q

theorem nativeProductEndPushforward_apply (side : Bool) (anchor : physicalEndOpen G side)
    (V : (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) →
        TangentSpace Completion.ambientEndModel p)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    nativeProductEndPushforward G side anchor V q =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side)
        (nativeProductEndParameter G side anchor q)
        (V (nativeProductEndParameter G side anchor q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hi := nativeProductEndParameter_mfderiv_isInvertible G side anchor q hq
  have h := nativeProductEndPoint_parameter_mfderiv G side anchor q hq
    (nativeProductEndPushforward G side anchor V q)
  have hv : mfderiv (𝓡 4) Completion.ambientEndModel
      (nativeProductEndParameter G side anchor) q
      (nativeProductEndPushforward G side anchor V q) =
        V (nativeProductEndParameter G side anchor q) := hi.self_apply_inverse _
  rw [hv] at h
  exact h.symm

theorem nativeProductEndPushforward_atPoint (side : Bool) (anchor : physicalEndOpen G side)
    (V : (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) →
        TangentSpace Completion.ambientEndModel p)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    nativeProductEndPushforward G side anchor V (nativeProductEndPoint G side p) =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p (V p) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have h := nativeProductEndPushforward_apply G side anchor V
    (nativeProductEndPoint G side p) ⟨(p.1.val,p.2),rfl⟩
  exact h.trans (congrArg
    (fun y : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime =>
      (mfderiv Completion.ambientEndModel (𝓡 4)
        (nativeProductEndPoint G side) y (V y) : Model 4))
    (nativeProductEndParameter_point G side anchor p))

theorem nativeProductEndPushforward_contMDiffAt (side : Bool) (anchor : physicalEndOpen G side)
    (V : (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) →
        TangentSpace Completion.ambientEndModel p)
    (hV : ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p => (⟨p,V p⟩ : TangentBundle Completion.ambientEndModel _)))
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,nativeProductEndPushforward G side anchor V y⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (hV (nativeProductEndParameter G side anchor q)).mpullback_vectorField_preimage
    (nativeProductEndParameter_contMDiffAt G side anchor q hq)
    (nativeProductEndParameter_mfderiv_isInvertible G side anchor q hq) (by simp)

theorem nativeProductEndPushforward_mlieBracket (side : Bool)
    (anchor : physicalEndOpen G side)
    (V W : (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) →
        TangentSpace Completion.ambientEndModel p)
    (hV : ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p => (⟨p,V p⟩ : TangentBundle Completion.ambientEndModel _)))
    (hW : ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p => (⟨p,W p⟩ : TangentBundle Completion.ambientEndModel _)))
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    _root_.VectorField.mlieBracket (𝓡 4) (nativeProductEndPushforward G side anchor V)
        (nativeProductEndPushforward G side anchor W) q =
      nativeProductEndPushforward G side anchor
        (_root_.VectorField.mlieBracket Completion.ambientEndModel V W) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (ASDGeometry.Complement G) :=
    IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold Completion.ambientEndModel (minSmoothness ℝ 2)
      (KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :=
    IsManifold.of_le (n := ∞) (by simp)
  exact (_root_.VectorField.mpullback_mlieBracket
    ((hV (nativeProductEndParameter G side anchor q)).mdifferentiableAt (by simp))
    ((hW (nativeProductEndParameter G side anchor q)).mdifferentiableAt (by simp))
    (nativeProductEndParameter_contMDiffAt G side anchor q hq) (by simp)).symm

/-- Global physical tests with the same actual end germ. The genuine
open-domain smoothness needed for the bump is supplied above. -/
theorem nativeProductEndPushforward_globalExtension (side : Bool)
    (anchor : physicalEndOpen G side)
    (V : (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) →
        TangentSpace Completion.ambientEndModel p)
    (hV : ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p => (⟨p,V p⟩ : TangentBundle Completion.ambientEndModel _)))
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∃ X : (y : ASDGeometry.Complement G) → TangentSpace (𝓡 4) y,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun y => (⟨y,X y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) ∧
      X =ᶠ[𝓝 q] nativeProductEndPushforward G side anchor V := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : ∀ y : ASDGeometry.Complement G, NormedAddCommGroup (TangentSpace (𝓡 4) y) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : ∀ y : ASDGeometry.Complement G, InnerProductSpace ℝ (TangentSpace (𝓡 4) y) :=
    fun _ => inferInstanceAs (InnerProductSpace ℝ (Model 4))
  apply nativeLocalSection_smoothExtension (Model 4)
    (nativeProductEndPushforward G side anchor V) (physicalEndOpen G side)
    (physicalEndOpen G side).isOpen _ q hq
  intro y hy
  exact (nativeProductEndPushforward_contMDiffAt G side anchor V hV y hy).contMDiffWithinAt

/-- The actual physical bracket of two spatially lifted boundary fields
is the actual lift of the original boundary bracket. -/
theorem nativeProductEndLeftPushforward_mlieBracket (side : Bool)
    (anchor : physicalEndOpen G side)
    (X Y : (x : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) _)))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 3) _)))
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    _root_.VectorField.mlieBracket (𝓡 4)
      (nativeProductEndPushforward G side anchor (fun q => (X q.1,0)))
      (nativeProductEndPushforward G side anchor (fun q => (Y q.1,0)))
      (nativeProductEndPoint G side p) =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p
        (_root_.VectorField.mlieBracket (𝓡 3) X Y p.1,0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [nativeProductEndPushforward_mlieBracket G side anchor _ _
    (nativeProductEndLeftLift_contMDiff side X hX)
    (nativeProductEndLeftLift_contMDiff side Y hY) _ ⟨(p.1.val,p.2),rfl⟩,
    nativeProductEndPushforward_atPoint]
  rw [mlieBracket_left_lift (𝓡 3) 𝓘(ℝ,ℝ) X Y p
    ((hX p.1).mdifferentiableAt (by simp)) ((hY p.1).mdifferentiableAt (by simp))]

#print axioms nativeProductEndPushforward_globalExtension
#print axioms nativeProductEndLeftPushforward_mlieBracket

end KnotHolonomy.ContractRevision20261020.NativeProductEndFields
