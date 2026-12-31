import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives
import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicDiracSymbol
import KnotHolonomy.ProofExecution20261113.S4StereographicCliffordCoefficientSmoothness
import KnotHolonomy.ProofExecution20261113.S4StereographicDiracContraction
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open MeasureTheory
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

namespace KnotHolonomy.ProofExecution20261113.S4TwistedStereographicDiracOperator

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B305:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bcc88a775881_B305_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B305" then
    IO.FS.withFile "B305_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev Operator := Coordinates →L[ℂ] Coordinates

private def addColumn (j : Column) : Coordinates →L[ℂ] Operator :=
  ContinuousLinearMap.smulRightL ℂ Coordinates Coordinates (EuclideanSpace.proj (𝕜 := ℂ) j)

private def fromColumns (col : Column → Coordinates) : Operator :=
  ∑ j : Column, addColumn j (col j)

private theorem fromColumns_apply (col : Column → Coordinates) (v : Coordinates) :
    fromColumns col v = ∑ j : Column, v j • col j := by
  simp only [fromColumns, _root_.sum_apply, addColumn, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]

private theorem smooth_from_columns (O : Set E4) (col : Column → E4 → Coordinates)
    (h : ∀ j : Column, ContDiffOn ℝ ∞ (col j) O) :
    ContDiffOn ℝ ∞ (fun x : E4 => fromColumns (fun j => col j x)) O := by
  apply ContDiffOn.sum (s := Finset.univ)
  intro j _
  exact ((addColumn j).restrictScalars ℝ).contDiff.comp_contDiffOn (h j)

private def lowerOrder (P : Fin 4 → E4 → Operator)
    (γ : Fin 4 → Column → E4 → Coordinates) (x : E4) : Operator :=
  ∑ i : Fin 4, (P i x).comp (fromColumns (fun j => γ i j x))

private theorem lowerOrder_apply (P : Fin 4 → E4 → Operator)
    (γ : Fin 4 → Column → E4 → Coordinates) (x : E4) (v : Coordinates) :
    lowerOrder P γ x v = ∑ i : Fin 4, P i x (∑ j : Column, v j • γ i j x) := by
  simp only [lowerOrder, _root_.sum_apply, ContinuousLinearMap.comp_apply, fromColumns_apply]

private theorem smooth_lower_order (O : Set E4) (P : Fin 4 → E4 → Operator)
    (γ : Fin 4 → Column → E4 → Coordinates)
    (hP : ∀ i : Fin 4, ContDiffOn ℝ ∞ (P i) O)
    (hγ : ∀ (i : Fin 4) (j : Column), ContDiffOn ℝ ∞ (γ i j) O) :
    ContDiffOn ℝ ∞ (lowerOrder P γ) O := by
  have hComp : IsBoundedBilinearMap ℝ (fun z : Operator × Operator => z.1.comp z.2) := by
    refine ⟨?_, ?_, ?_, ?_, 1, zero_lt_one, ?_⟩
    · intro a b c
      exact ContinuousLinearMap.add_comp a b c
    · intro r a b
      exact ContinuousLinearMap.smul_comp r a b
    · intro a b c
      exact ContinuousLinearMap.comp_add a b c
    · intro r a b
      exact ContinuousLinearMap.comp_smul a r b
    · intro a b
      simpa only [one_mul] using a.opNorm_comp_le b
  apply ContDiffOn.sum (s := Finset.univ)
  intro i _
  exact hComp.contDiff.comp₂_contDiffOn (hP i) (smooth_from_columns O (γ i) (hγ i))

private def linearCoordinates {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (col : Column → F) : F →ₗ[ℂ] Coordinates :=
  (WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun j : Column => (innerSL ℂ (col j)).toLinearMap))

private theorem read_contraction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (read : G →ₗ[ℂ] Coordinates) (d : G) (term : Fin 4 → G)
    (P : Fin 4 → Operator) (derivative : Fin 4 → Coordinates)
    (γ : Fin 4 → Column → Coordinates) (v : Coordinates)
    (hSum : d = ∑ i : Fin 4, term i)
    (hTerm : ∀ i : Fin 4,
      read (term i) = P i (derivative i + ∑ j : Column, v j • γ i j)) :
    read d = (∑ i : Fin 4, P i (derivative i)) +
      ∑ i : Fin 4, P i (∑ j : Column, v j • γ i j) := by
  rw [hSum, map_sum]
  simp only [hTerm, map_add, Finset.sum_add_distrib]

run_cmd recordBoundary "EXACT_FINITE_OPERATOR_ASSEMBLY_END"

private abbrev plusColumn (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4)
    (j : Column) (p : S4) : TwistedPlus E p :=
  ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)

private abbrev minusColumn (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4)
    (j : Column) (p : S4) : TwistedMinus E p :=
  ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)

private abbrev plusRead (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4)
    (z : TwistedPlus E p) : Coordinates :=
  WithLp.toLp 2 (fun j : Column => inner ℂ (plusColumn E a b j p) z)

private abbrev minusRead (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4)
    (z : TwistedMinus E p) : Coordinates :=
  WithLp.toLp 2 (fun j : Column => inner ℂ (minusColumn E a b j p) z)

private abbrev dualDirection (c : Bool) (i : Fin 4) (x : E4) :=
  (conformalFactor x ^ 2)⁻¹ • nativeTangent c x (basis i)

private abbrev principalPlusColumn (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4)
    (c : Bool) (i : Fin 4) (j : Column) (x : E4) : Coordinates :=
  minusRead E a b (sphereMap c x) (twistedCliffordPlus E (sphereMap c x)
    (dualDirection c i x) (plusColumn E a b j (sphereMap c x)))

private abbrev principalMinusColumn (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4)
    (c : Bool) (i : Fin 4) (j : Column) (x : E4) : Coordinates :=
  plusRead E a b (sphereMap c x) (twistedCliffordMinus E (sphereMap c x)
    (dualDirection c i x) (minusColumn E a b j (sphereMap c x)))

private abbrev principalPlus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (c : Bool) (i : Fin 4) (x : E4) : Operator :=
  fromColumns (fun j => principalPlusColumn E a b c i j x)

private abbrev principalMinus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (c : Bool) (i : Fin 4) (x : E4) : Operator :=
  fromColumns (fun j => principalMinusColumn E a b c i j x)

private theorem native_chart_symbol_values (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (c : Bool) (x : E4) :
    let p := sphereMap c x;
    p ∈ S4LocalTwistedCharts.plusBase E a b → p ∈ S4LocalTwistedCharts.minusBase E a b →
    let P := fun i => principalPlus E a b c i x;
    let Q := fun i => principalMinus E a b c i x;
    (∀ (i : Fin 4) (z : TwistedPlus E p),
      minusRead E a b p (twistedCliffordPlus E p (dualDirection c i x) z) =
        P i (plusRead E a b p z)) ∧
    (∀ (i : Fin 4) (z : TwistedMinus E p),
      plusRead E a b p (twistedCliffordMinus E p (dualDirection c i x) z) =
        Q i (minusRead E a b p z)) ∧
    ∀ (ξ : E4) (v : Coordinates),
      ‖∑ i : Fin 4, ξ i • P i v‖ ^ 2 =
        (conformalFactor x ^ 2)⁻¹ * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ∧
      ‖∑ i : Fin 4, ξ i • Q i v‖ ^ 2 =
        (conformalFactor x ^ 2)⁻¹ * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 := by
  intro p hp hm P Q
  obtain ⟨Ip, Im, hIp, hIm, hInvP, hInvM, hNormP, hNormQ⟩ :=
    S4TwistedStereographicDiracSymbol.exists_actual_paired_unitary_stereographic_dirac_symbol
      E a b c x hp hm
  have hReadP (z : TwistedPlus E p) : Ip z = plusRead E a b p z := by
    apply PiLp.ext
    intro j
    exact hIp z j
  have hReadM (z : TwistedMinus E p) : Im z = minusRead E a b p z := by
    apply PiLp.ext
    intro j
    exact hIm z j
  have hEqP (i : Fin 4) (v : Coordinates) :
      P i v = Im (twistedCliffordPlus E p (dualDirection c i x) (Ip.symm v)) := by
    let D := twistedCliffordPlus E p (dualDirection c i x)
    let R := linearCoordinates (fun j => minusColumn E a b j p)
    have hRead (z : TwistedMinus E p) : Im z = R z := hReadM z
    change fromColumns (fun j => principalPlusColumn E a b c i j x) v = Im (D (Ip.symm v))
    rw [fromColumns_apply, hInvP v, hRead]
    change (∑ j : Column, v j • R (D (plusColumn E a b j p))) =
      R (D (∑ j : Column, v j • plusColumn E a b j p))
    simp only [map_sum, map_smul]
  have hEqQ (i : Fin 4) (v : Coordinates) :
      Q i v = Ip (twistedCliffordMinus E p (dualDirection c i x) (Im.symm v)) := by
    let D := twistedCliffordMinus E p (dualDirection c i x)
    let R := linearCoordinates (fun j => plusColumn E a b j p)
    have hRead (z : TwistedPlus E p) : Ip z = R z := hReadP z
    change fromColumns (fun j => principalMinusColumn E a b c i j x) v = Ip (D (Im.symm v))
    rw [fromColumns_apply, hInvM v, hRead]
    change (∑ j : Column, v j • R (D (minusColumn E a b j p))) =
      R (D (∑ j : Column, v j • minusColumn E a b j p))
    simp only [map_sum, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro i z
    rw [hEqP, ← hReadP z, LinearIsometryEquiv.symm_apply_apply, hReadM]
  · intro i z
    rw [hEqQ, ← hReadM z, LinearIsometryEquiv.symm_apply_apply, hReadP]
  · intro ξ v
    constructor
    · have h := hNormP ξ v
      change ‖∑ i : Fin 4, ξ i • Im
        (twistedCliffordPlus E p (dualDirection c i x) (Ip.symm v))‖ ^ 2 = _ at h
      simpa only [← hEqP] using h
    · have h := hNormQ ξ v
      change ‖∑ i : Fin 4, ξ i • Ip
        (twistedCliffordMinus E p (dualDirection c i x) (Im.symm v))‖ ^ 2 = _ at h
      simpa only [← hEqQ] using h

run_cmd recordBoundary "ACTUAL_UNITARY_SYMBOL_TRANSPORT_END"

theorem exists_actual_smooth_chiral_stereographic_dirac_operators :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    ∀ (a b : S4) (c : Bool),
      let Uplus := S4LocalTwistedCharts.plusBase E a b;
      let Uminus := S4LocalTwistedCharts.minusBase E a b;
      let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
      let B := Fin 2 × Fin 2;
      let C := EuclideanSpace ℂ B;
      let p := sphereMap c;
      let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
      let q := fun x : E4 => (conformalFactor x ^ 2)⁻¹;
      let cp := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let cm := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let coordP := fun (y : S4) (z : TwistedPlus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cp j y) z) : C);
      let coordM := fun (y : S4) (z : TwistedMinus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cm j y) z) : C);
      let Dplus := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
      let Dminus := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
      let γP := fun (i : Fin 4) (j : B) (x : E4) => coordP (p x) (Dplus (cp j) (p x) (Y i x));
      let γM := fun (i : Fin 4) (j : B) (x : E4) => coordM (p x) (Dminus (cm j) (p x) (Y i x));
      ∃ (P Q : Fin 4 → E4 → C →L[ℂ] C) (L N : E4 → C →L[ℂ] C),
        (∀ (i : Fin 4) (x : E4) (v : C),
          P i x v = ∑ j : B, v j • coordM (p x)
            (S4TwistedClifford.twistedCliffordPlus E (p x) (q x • Y i x) (cp j (p x)))) ∧
        (∀ (i : Fin 4) (x : E4) (v : C),
          Q i x v = ∑ j : B, v j • coordP (p x)
            (S4TwistedClifford.twistedCliffordMinus E (p x) (q x • Y i x) (cm j (p x)))) ∧
        (∀ (x : E4) (v : C), L x v = ∑ i : Fin 4, P i x (∑ j : B, v j • γP i j x)) ∧
        (∀ (x : E4) (v : C), N x v = ∑ i : Fin 4, Q i x (∑ j : B, v j • γM i j x)) ∧
        (∀ i : Fin 4, ContDiffOn ℝ ∞ (P i) O ∧ ContDiffOn ℝ ∞ (Q i) O) ∧
        (ContDiffOn ℝ ∞ L O ∧ ContDiffOn ℝ ∞ N O) ∧
        (∀ x : E4, x ∈ O → ∀ (ξ : E4) (v : C),
          ‖∑ i : Fin 4, ξ i • P i x v‖ ^ 2 = q x * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ∧
          ‖∑ i : Fin 4, ξ i • Q i x v‖ ^ 2 = q x * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2) ∧
        (∀ σ : (y : S4) → TwistedPlus E y,
          ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (σ y)) Uplus →
          let f := fun x : E4 => coordP (p x) (σ (p x));
          ContDiffOn ℝ ∞ f O ∧
          ∀ x : E4, x ∈ O →
            coordM (p x) (S4TwistedDirac.diracPlus E A σ (p x)) =
              (∑ i : Fin 4, P i x (fderiv ℝ f x (basis i))) + L x (f x)) ∧
        (∀ σ : (y : S4) → TwistedMinus E y,
          ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (σ y)) Uminus →
          let f := fun x : E4 => coordM (p x) (σ (p x));
          ContDiffOn ℝ ∞ f O ∧
          ∀ x : E4, x ∈ O →
            coordP (p x) (S4TwistedDirac.diracMinus E A σ (p x)) =
              (∑ i : Fin 4, Q i x (fderiv ℝ f x (basis i))) + N x (f x)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hHermitian a b c Uplus Uminus O B C p Y q cp cm coordP coordM Dplus Dminus γP γM
  let P := principalPlus E a b c
  let Q := principalMinus E a b c
  let L := lowerOrder P γP
  let N := lowerOrder Q γM
  have hPrincipal := S4StereographicCliffordCoefficientSmoothness.actual_chiral_stereographic_clifford_coefficients_smooth
    E a b c
  have hPlus := S4TwistedStereographicCovariantDerivatives.twistedPlus_stereographic_covariant_derivative
    E A hA hComplex hHermitian a b c
  have hMinus := S4TwistedStereographicCovariantDerivatives.twistedMinus_stereographic_covariant_derivative
    E A hA hComplex hHermitian a b c
  have hPSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (P i) O :=
    smooth_from_columns O (principalPlusColumn E a b c i) (hPrincipal.1 i)
  have hQSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (Q i) O :=
    smooth_from_columns O (principalMinusColumn E a b c i) (hPrincipal.2 i)
  have hγP (i : Fin 4) (j : B) : ContDiffOn ℝ ∞ (γP i j) O :=
    (hPlus.1 i j).mono (fun _ hx => hx.1)
  have hγM (i : Fin 4) (j : B) : ContDiffOn ℝ ∞ (γM i j) O :=
    (hMinus.1 i j).mono (fun _ hx => hx.2)
  have hL (x : E4) (v : C) : L x v = ∑ i : Fin 4, P i x (∑ j : B, v j • γP i j x) :=
    lowerOrder_apply P γP x v
  have hN (x : E4) (v : C) : N x v = ∑ i : Fin 4, Q i x (∑ j : B, v j • γM i j x) :=
    lowerOrder_apply Q γM x v
  refine ⟨P, Q, L, N, ?_, ?_, hL, hN, fun i => ⟨hPSmooth i, hQSmooth i⟩,
    ⟨smooth_lower_order O P γP hPSmooth hγP, smooth_lower_order O Q γM hQSmooth hγM⟩, ?_, ?_, ?_⟩
  · intro i x v
    exact fromColumns_apply (fun j => principalPlusColumn E a b c i j x) v
  · intro i x v
    exact fromColumns_apply (fun j => principalMinusColumn E a b c i j x) v
  · intro x hx ξ v
    exact (native_chart_symbol_values E a b c x hx.1 hx.2).2.2 ξ v
  · intro σ hσ f
    obtain ⟨hSmooth, hDerivative⟩ := hPlus.2.2 σ hσ
    refine ⟨hSmooth.mono (fun _ hx => hx.1), ?_⟩
    intro x hx
    let jet := Dplus σ (p x)
    let term (i : Fin 4) : TwistedMinus E (p x) :=
      twistedCliffordPlus E (p x) (q x • Y i x) (jet (Y i x))
    let read := linearCoordinates (fun j => cm j (p x))
    have hSum : S4TwistedDirac.diracPlus E A σ (p x) = ∑ i : Fin 4, term i := by
      rw [S4TwistedDirac.dirac_data_values.1 E A]
      exact (S4StereographicDiracContraction.actual_chiral_dirac_contraction_in_stereographic_directions
        E c x).1 jet
    have hTerm (i : Fin 4) : read (term i) =
        P i x (fderiv ℝ f x (basis i) + ∑ j : B, f x j • γP i j x) := by
      change coordM (p x) (term i) = _
      have hAct : coordM (p x) (term i) = P i x (coordP (p x) (jet (Y i x))) :=
        (native_chart_symbol_values E a b c x hx.1 hx.2).1 i (jet (Y i x))
      have hLocal : coordP (p x) (jet (Y i x)) =
          fderiv ℝ f x (basis i) + ∑ j : B, f x j • γP i j x :=
        hDerivative i x hx.1
      rw [hAct, hLocal]
    rw [hL x (f x)]
    change read (S4TwistedDirac.diracPlus E A σ (p x)) = _
    exact read_contraction read _ term (fun i => P i x) (fun i => fderiv ℝ f x (basis i))
      (fun i j => γP i j x) (f x) hSum hTerm
  · intro σ hσ f
    obtain ⟨hSmooth, hDerivative⟩ := hMinus.2.2 σ hσ
    refine ⟨hSmooth.mono (fun _ hx => hx.2), ?_⟩
    intro x hx
    let jet := Dminus σ (p x)
    let term (i : Fin 4) : TwistedPlus E (p x) :=
      twistedCliffordMinus E (p x) (q x • Y i x) (jet (Y i x))
    let read := linearCoordinates (fun j => cp j (p x))
    have hSum : S4TwistedDirac.diracMinus E A σ (p x) = ∑ i : Fin 4, term i := by
      rw [S4TwistedDirac.dirac_data_values.2 E A]
      exact (S4StereographicDiracContraction.actual_chiral_dirac_contraction_in_stereographic_directions
        E c x).2 jet
    have hTerm (i : Fin 4) : read (term i) =
        Q i x (fderiv ℝ f x (basis i) + ∑ j : B, f x j • γM i j x) := by
      change coordP (p x) (term i) = _
      have hAct : coordP (p x) (term i) = Q i x (coordM (p x) (jet (Y i x))) :=
        (native_chart_symbol_values E a b c x hx.1 hx.2).2.1 i (jet (Y i x))
      have hLocal : coordM (p x) (jet (Y i x)) =
          fderiv ℝ f x (basis i) + ∑ j : B, f x j • γM i j x :=
        hDerivative i x hx.2
      rw [hAct, hLocal]
    rw [hN x (f x)]
    change read (S4TwistedDirac.diracMinus E A σ (p x)) = _
    exact read_contraction read _ term (fun i => Q i x) (fun i => fderiv ℝ f x (basis i))
      (fun i j => γM i j x) (f x) hSum hTerm

run_cmd recordBoundary "BOTH_ACTUAL_FULL_STEREOGRAPHIC_DIRAC_OPERATORS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedStereographicDiracOperator

set_option linter.ambiguousOpen false
