import CT06AbsoluteEvaluation
import CT06ActualIsomorphisms
import CT06OriginalPairingEvaluation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06IntersectionPreservation

open DifferentialGeometry.Topology
open CT06OriginalFrontCap24 CT06RelativeCap24Cycle CT06NativeCapHomology
open CT06OriginalCapNaturality CT06OriginalRawCapExtension CT06OriginalAbsoluteForgetSquare
open CT06NativeEvaluation CT06AbsoluteEvaluation CT06ActualIsomorphisms
open CT06OriginalNativeDuality CT06OriginalPairingEvaluation CT05Packet
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology

abbrev HabsoluteFour (P : TopPair.{0}) := ((abs ℤ P).sc 4).homology

/-- The actual absolute-to-relative map H4(X) -> H4(X,B). -/
def rho_X (P : TopPair.{0}) : HabsoluteFour P ⟶ Htop ℤ P :=
  HomologicalComplex.homologyMap (P.singularChainComplexπ (coef ℤ)) 4

/-- Capping with the chosen actual absolute top class, after its relative
projection. `relativeCap_original_on_chain` proves this is the original cap. -/
def D_X (P : TopPair.{0}) (zX : HabsoluteFour P) (a : Hco ℤ P) : Habs ℤ P :=
  capOnHomology ℤ P a ((rho_X P).hom zX)

/-- Dictionary009 §5's intrinsic cap-inverse/Kronecker formula. Support is
forgotten by the original j_X before the absolute evaluation. The function
depends only on X, its actual top class, and the native cap; never on T.pairing. -/
def Q_X (P : TopPair.{0}) (zX : HabsoluteFour P)
    (hD : Function.Bijective (D_X P zX)) (h k : Habs ℤ P) : ℤ :=
  absoluteEvaluate P ((forgetTwo P).hom ((Equiv.ofBijective (D_X P zX) hD).symm h)) k

theorem Q_X_inverse_proof_independent (P : TopPair.{0}) (zX : HabsoluteFour P)
    (hD hD' : Function.Bijective (D_X P zX)) : Q_X P zX hD = Q_X P zX hD' := rfl

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

def originalRelativeFundamentalClass (T : TopologyData d.disk)
    (hz4 : AmbientFundamentalCycle d.disk T.ambientCycle) : Htop ℤ (Wp x d) :=
  sourceTopClass (GlobalBlowup d.disk) (AmbientBoundary d.disk) T.ambientCycle hz4.1

def D_W (T : TopologyData d.disk) (hz4 : AmbientFundamentalCycle d.disk T.ambientCycle)
    (a : Hco ℤ (Wp x d)) : Habs ℤ (Wp x d) :=
  sourceCapDuality (GlobalBlowup d.disk) (AmbientBoundary d.disk) T.ambientCycle hz4.1 a

theorem D_W_is_original_native_cap (T : TopologyData d.disk)
    (hz4 : AmbientFundamentalCycle d.disk T.ambientCycle) (a : Hco ℤ (Wp x d)) :
    D_W x d T hz4 a = capOnHomology ℤ (Wp x d) a
      (originalRelativeFundamentalClass x d T hz4) := rfl

/-- Exactly the still-required CT04 comparison, on the actual integer groups.
For the positive application, zX must be the original positive [X]. This
predicate alone does not assert or manufacture that positive identification. -/
def CT04FundamentalClassComparison (T : TopologyData d.disk)
    (hz4 : AmbientFundamentalCycle d.disk T.ambientCycle)
    (zX : HabsoluteFour (Xp x d S.completion)) : Prop :=
  (topPush ℤ (originalRawCapPairMap x d n S)).hom
      (originalRelativeFundamentalClass x d T hz4) =
    (rho_X (Xp x d S.completion)).hom zX

/-- D_X e = i_* D_W, for the actual collar pair map and the literal inclusion.
Their comparison uses the checked absolute homotopy, not a fictitious pair map. -/
theorem actual_CT06_D_X_extension (T : TopologyData d.disk)
    (hz4 : AmbientFundamentalCycle d.disk T.ambientCycle)
    (zX : HabsoluteFour (Xp x d S.completion))
    (hTop : CT04FundamentalClassComparison x d n S T hz4 zX)
    (a : Hco ℤ (Wp x d)) :
    D_X (Xp x d S.completion) zX ((actual_CT05_Raw_CT06_extension x d n S).hom a) =
      (literalPush ℤ x d S.completion).hom (D_W x d T hz4 a) := by
  rw [D_W_is_original_native_cap]
  exact (actual_CT06_Raw_cap_literal_extension x d n S a
    (originalRelativeFundamentalClass x d T hz4) ((rho_X (Xp x d S.completion)).hom zX) hTop).symm

/-- i* j_X e = j_W, reusing the approved literal forget-support square. -/
theorem actual_CT06_forget_extension :
    actual_CT05_Raw_CT06_extension x d n S ≫ forgetTwo (Xp x d S.completion) ≫
      literalRestrictionTwo x d S.completion = forgetTwo (Wp x d) :=
  actual_CT06_Raw_extension_forget_square x d n S

theorem actual_CT06_D_W_bijective (T : TopologyData d.disk) (hT : T.Conditions) :
    Function.Bijective (D_W x d T hT.1) :=
  original_PD_native_bijective d.disk T.ambientCycle hT.1.1 hT.2.2.1.1

/-- D_X bijectivity is derived from the original hQ, CT05, and actual integral
Mayer-Vietoris. It is an output here, not an added Poincare-duality assumption. -/
theorem actual_CT06_D_X_bijective (T : TopologyData d.disk) (hT : T.Conditions)
    (zX : HabsoluteFour (Xp x d S.completion))
    (hTop : CT04FundamentalClassComparison x d n S T hT.1 zX) :
    Function.Bijective (D_X (Xp x d S.completion) zX) := by
  have he := actual_CT06_extension_bijective x d n S
  have hi := actual_CT06_literalPush_bijective x d n S
  have hw := actual_CT06_D_W_bijective x d T hT
  constructor
  · intro a b hab
    obtain ⟨aw,rfl⟩ := he.2 a
    obtain ⟨bw,rfl⟩ := he.2 b
    have hiw : (literalPush ℤ x d S.completion).hom (D_W x d T hT.1 aw) =
        (literalPush ℤ x d S.completion).hom (D_W x d T hT.1 bw) := by
      rw [← actual_CT06_D_X_extension x d n S T hT.1 zX hTop,
        ← actual_CT06_D_X_extension x d n S T hT.1 zX hTop]
      exact hab
    exact congrArg (actual_CT05_Raw_CT06_extension x d n S).hom (hw.1 (hi.1 hiw))
  · intro h
    obtain ⟨hW,hhW⟩ := hi.2 h
    obtain ⟨a,ha⟩ := hw.2 hW
    refine ⟨(actual_CT05_Raw_CT06_extension x d n S).hom a,?_⟩
    rw [actual_CT06_D_X_extension x d n S T hT.1 zX hTop,ha,hhW]

/-- All original T,h,k. The only extra geometric premise is the exact CT04
top-class comparison. Supplying the original positive [X] is a separate,
currently unfinished CT04 obligation; no signed cycle is relabeled positive. -/
theorem actual_CT06_Raw_pairing_preservation
    (T : TopologyData d.disk) (hT : T.Conditions)
    (zX : HabsoluteFour (Xp x d S.completion))
    (hTop : CT04FundamentalClassComparison x d n S T hT.1 zX)
    (h k : integralSingularHomology 2 (GlobalBlowup d.disk)) :
    Q_X (Xp x d S.completion) zX (actual_CT06_D_X_bijective x d n S T hT zX hTop)
      ((literalPush ℤ x d S.completion).hom h)
      ((literalPush ℤ x d S.completion).hom k) = T.pairing h k := by
  obtain ⟨a,ha⟩ := (actual_CT06_D_W_bijective x d T hT).2 h
  let hDX := actual_CT06_D_X_bijective x d n S T hT zX hTop
  have hd : D_X (Xp x d S.completion) zX
      ((actual_CT05_Raw_CT06_extension x d n S).hom a) =
        (literalPush ℤ x d S.completion).hom h := by
    rw [actual_CT06_D_X_extension x d n S T hT.1 zX hTop,ha]
  have hinv : (Equiv.ofBijective (D_X (Xp x d S.completion) zX) hDX).symm
      ((literalPush ℤ x d S.completion).hom h) =
        (actual_CT05_Raw_CT06_extension x d n S).hom a := by
    apply (Equiv.ofBijective (D_X (Xp x d S.completion) zX) hDX).injective
    exact (Equiv.apply_symm_apply _ _).trans hd.symm
  unfold Q_X
  rw [hinv,absoluteEvaluate_forget,actual_CT06_Raw_extension_evaluation]
  have hQ := original_hQ_native_evaluation d.disk T.ambientCycle hT.1.1
    T.pairing hT.2.2.1 a k
  exact hQ.symm.trans (congrArg (fun v => T.pairing v k) ha)

#print axioms actual_CT06_D_X_extension
#print axioms actual_CT06_forget_extension
#print axioms actual_CT06_D_W_bijective
#print axioms actual_CT06_D_X_bijective
#print axioms actual_CT06_Raw_pairing_preservation

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06IntersectionPreservation
