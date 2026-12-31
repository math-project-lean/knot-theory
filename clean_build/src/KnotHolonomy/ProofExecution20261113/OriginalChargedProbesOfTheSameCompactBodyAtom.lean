import Lean
import KnotHolonomy.ProofExecution20261113.OriginalSplitCartanStabilizersKillTheWholeInteriorBody
import KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalCompactBodyAffineAtomFirstJet
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 650000
open OriginalNativeCompactInteriorHolonomyEnergy
open OriginalSplitCartanStabilizersKillTheWholeInteriorBody
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open private realStar realContinuousBilinear actualProject actualRead actualRead_eq
  read_actualProject skewTracePart_fixed from
  KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra

namespace KnotHolonomy.ProofExecution20261113.OriginalChargedProbesOfTheSameCompactBodyAtom
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- Real threshold in the normalized trace metric; the ratio is zero
on an open interval around zero, not merely defined at one point. -/
def normalCut (r s : ℝ) : ℝ := Real.smoothTransition ((s-r)/r)
def normalRatio (r s : ℝ) : ℝ := normalCut r s / Real.sqrt s

private theorem normalLow (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s ≤ r) :
    normalCut r s = 0 ∧ normalRatio r s = 0 := by
  have h : normalCut r s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hr.le)
  exact ⟨h,by rw [normalRatio,h,zero_div]⟩

private theorem normalHigh (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 2*r ≤ s) :
    normalCut r s = 1 ∧ normalRatio r s = (Real.sqrt s)⁻¹ := by
  have h : normalCut r s = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith))
  exact ⟨h,by rw [normalRatio,h,one_div]⟩

private theorem cutSmooth (r : ℝ) : ContDiff ℝ ∞ (normalCut r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const r)

private theorem ratioSmooth (r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (normalRatio r) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hp : 0 < s
  · exact (cutSmooth r).contDiffAt.div (contDiffAt_id.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'
  · have hz : normalRatio r =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds (lt_of_le_of_lt (le_of_not_gt hp) hr)] with y hy
      exact (normalLow r hr y hy.le).2
    exact contDiffAt_const.congr_of_eventuallyEq hz

private def mm : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  realContinuousBilinear (LinearMap.mul ℝ Matrix2)

private def traceR : Matrix2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (Matrix.trace A).re
    map_add' := fun A B => by simp
    map_smul' := fun t A => by simp [Matrix.trace_smul,Complex.real_smul] }

private theorem smoothMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix2} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun p => A p * B p) :=
  (mm.contDiff.comp hA).clm_apply hB

private theorem mulJet {A B : ℝ → Matrix2} {a b : Matrix2}
    (hA : HasDerivAt A a 0) (hB : HasDerivAt B b 0) :
    HasDerivAt (fun p => A p * B p) (a * B 0 + A 0 * b) 0 := by
  have h : HasDerivAt (fun p => mm (A p)) (mm a) 0 :=
    mm.hasFDerivAt.comp_hasDerivAt 0 hA
  exact h.clm_apply hB

private theorem projectRead (A : Matrix2) :
    ASDAdjoint.modelMatrix (actualProject A) = skewTracePart A := by
  exact (actualRead_eq _).symm.trans (read_actualProject A)

private def prM : Matrix2 →L[ℝ] Matrix2 := actualRead.comp actualProject

private theorem prM_eq (A : Matrix2) : prM A = skewTracePart A :=
  read_actualProject A

private theorem prM_root (z : ℂ) : prM (X z) = X z := by
  rw [prM_eq]
  exact skewTracePart_fixed _ ((mem_su2 _).mp (X_mem_su2 z))

def normalScale (A : Matrix2) : ℝ := (-1/2 : ℝ) *
  (Matrix.trace ((A - star A) * (A - star A))).re

private theorem scaleSmooth : ContDiff ℝ ∞ normalScale := by
  have h : ContDiff ℝ ∞ (fun A : Matrix2 => A - star A) := contDiff_id.sub realStar.contDiff
  exact contDiff_const.mul (traceR.contDiff.comp (smoothMul h h))

/-- This polynomial ambient extension agrees on SU(2) with the literal
group commutator minus one. It differentiates the *same* tuple on its tangent. -/
def normalCom (A B : Matrix2) : Matrix2 := (A * B - B * A) * star A * star B

private theorem leftUnit (g : SU2) : star (g : Matrix2) * (g : Matrix2) = 1 :=
  congrArg (fun U : SU2 => (U : Matrix2)) (inv_mul_cancel g)
private theorem rightUnit (g : SU2) : (g : Matrix2) * star (g : Matrix2) = 1 :=
  congrArg (fun U : SU2 => (U : Matrix2)) (mul_inv_cancel g)

private theorem comFormula (A B : SU2) :
    normalCom A B = (A : Matrix2) * B * star (A : Matrix2) * star (B : Matrix2) - 1 := by
  rw [normalCom,sub_mul,sub_mul,mul_assoc (B : Matrix2) A, rightUnit, mul_one,rightUnit]

private def byGauge (g : SU2) (Z : Matrix2) :=
  (g : Matrix2) * Z * star (g : Matrix2)

private theorem gSub (g : SU2) (A B : Matrix2) :
    byGauge g A - byGauge g B = byGauge g (A-B) := by
  rw [byGauge,byGauge,byGauge,mul_sub,sub_mul]
private theorem gMul (g : SU2) (A B : Matrix2) :
    byGauge g A * byGauge g B = byGauge g (A*B) := by
  unfold byGauge
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (star (g : Matrix2)) (g : Matrix2),
    leftUnit, mul_one,mul_assoc (g : Matrix2) A B]
private theorem gStar (g : SU2) (A : Matrix2) :
    star (byGauge g A) = byGauge g (star A) := by
  simp only [byGauge,star_mul,star_star,mul_assoc]
private theorem gTrace (g : SU2) (A : Matrix2) :
    Matrix.trace (byGauge g A) = Matrix.trace A := by
  rw [byGauge,Matrix.trace_mul_comm,← mul_assoc (star (g : Matrix2)), leftUnit,one_mul]
private theorem gScale (g : SU2) (A : Matrix2) :
    normalScale (byGauge g A) = normalScale A := by
  simp only [normalScale,gStar,gSub,gMul,gTrace]
private theorem gSmul (g : SU2) (s : ℝ) (A : Matrix2) :
    s • byGauge g A = byGauge g (s • A) := by
  rw [byGauge,byGauge,mul_smul_comm,smul_mul_assoc]
private theorem gPr (g : SU2) (A : Matrix2) :
    prM (byGauge g A) = byGauge g (prM A) := by
  have hs : skewPart (byGauge g A) = byGauge g (skewPart A) := by
    rw [skewPart,gStar,gSub,skewPart]
    simp only [byGauge, mul_smul_comm,smul_mul_assoc]
  rw [prM_eq,prM_eq,skewTracePart,skewTracePart,hs,gTrace,← gSub]
  congr 1
  simp only [byGauge,mul_smul_comm,smul_mul_assoc,mul_one,rightUnit]

def chargedAmbient {n : ℕ} (i j : Fin n) (r : ℝ) (b : Bool)
    (z : Fin n → Matrix2) : ASDAdjoint.AdjointModel :=
  let A := z i
  let P := prM (normalCom A (z j))
  if b then normalRatio r (normalScale A) • actualProject ((A - star A) * P)
  else normalCut r (normalScale A) • actualProject (normalCom A (z j))

private theorem ambientSmooth {n : ℕ} (i j : Fin n) (r : ℝ) (hr : 0 < r) (b : Bool) :
    ContDiff ℝ ∞ (chargedAmbient i j r b) := by
  let A : (Fin n → Matrix2) → Matrix2 := fun z => z i
  let B : (Fin n → Matrix2) → Matrix2 := fun z => z j
  have ha : ContDiff ℝ ∞ A := contDiff_apply ℝ Matrix2 i
  have hb : ContDiff ℝ ∞ B := contDiff_apply ℝ Matrix2 j
  have has : ContDiff ℝ ∞ (fun z => star (A z)) := realStar.contDiff.comp ha
  have hbs : ContDiff ℝ ∞ (fun z => star (B z)) := realStar.contDiff.comp hb
  have hc : ContDiff ℝ ∞ (fun z => normalCom (A z) (B z)) :=
    smoothMul (smoothMul ((smoothMul ha hb).sub (smoothMul hb ha)) has) hbs
  cases b
  · exact ((cutSmooth r).comp (scaleSmooth.comp ha)).smul (actualProject.contDiff.comp hc)
  · exact ((ratioSmooth r hr).comp (scaleSmooth.comp ha)).smul
      (actualProject.contDiff.comp (smoothMul (ha.sub has) (prM.contDiff.comp hc)))

private theorem ambientRead {n : ℕ} (i j : Fin n) (r : ℝ) (b : Bool) (z : Fin n → Matrix2) :
    ASDAdjoint.modelMatrix (chargedAmbient i j r b z) =
      if b then normalRatio r (normalScale (z i)) •
        prM ((z i - star (z i)) * prM (normalCom (z i) (z j)))
      else normalCut r (normalScale (z i)) • prM (normalCom (z i) (z j)) := by
  have he (v : ASDAdjoint.AdjointModel) : ASDAdjoint.modelMatrix v = actualRead v :=
    (actualRead_eq v).symm
  rw [he]
  cases b <;> simp only [chargedAmbient,Bool.false_eq_true,if_false,if_true,map_smul]
  all_goals rfl

private theorem ambientEquivariant {n : ℕ} (i j : Fin n) (r : ℝ) (b : Bool)
    (g : SU2) (z : Fin n → SU2) :
    ASDAdjoint.modelMatrix (chargedAmbient i j r b (fun k => ((g * z k * g⁻¹ : SU2) : Matrix2))) =
      (g : Matrix2) * ASDAdjoint.modelMatrix (chargedAmbient i j r b (fun k => (z k : Matrix2))) *
        (g⁻¹ : SU2) := by
  change ASDAdjoint.modelMatrix (chargedAmbient i j r b (fun k => byGauge g (z k))) =
    byGauge g (ASDAdjoint.modelMatrix (chargedAmbient i j r b (fun k => (z k : Matrix2))))
  cases b <;> simp only [ambientRead, Bool.false_eq_true, if_false, if_true,normalCom,
    gScale,gStar,gMul,gSub,gPr,gSmul]

def chargedAtom (S : ASDSetup.Raw.{u} disk ν omega) (X₀ : Atom S)
    (i j : Fin X₀.arity) (r : ℝ) (hr : 0 < r) (b : Bool) : Atom S :=
  { X₀ with
    Φ := fun z => chargedAmbient i j r b (fun k => (z k : Matrix2))
    Φambient := chargedAmbient i j r b
    stableΦ := fun _ => rfl
    smoothΦ := ambientSmooth i j r hr b
    equivariantΦ := ambientEquivariant i j r b }

/-- Only the value and its finite-dimensional probes change. Neither
the geometry, nor any auxiliary field in the genuine transport changes. -/
def chargedChart (S : ASDSetup.Raw.{u} disk ν omega) (X₀ : Atom S)
    (i j : Fin X₀.arity) (r : ℝ) (hr : 0 < r) (b : Bool)
    (a v : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X₀ a v) :
    NativeAffineAtomCharts S (chargedAtom S X₀ i j r hr b) a v where
  A := F.A
  native := F.native
  χ := F.χ
  ψ := F.ψ
  χSupport := F.χSupport
  C t := ⟨(F.C t).frame,(F.C t).χ,(F.C t).ψ,(F.C t).colSmooth,(F.C t).hLie,
    (F.C t).connectionSmooth,(F.C t).basepoints,(F.C t).actualLoopPlateau⟩
  frame := F.frame
  columns := F.columns
  plateau := F.plateau

def ExpectedActualChargedBodyAtomPairB3047 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X₀ : Atom S) (i j : Fin X₀.arity) (r : ℝ) (hr : 0 < r) (b : Bool),
    let Y := chargedAtom S X₀ i j r hr b
    ContDiff ℝ ∞ (normalCut r) ∧ ContDiff ℝ ∞ (normalRatio r) ∧
    (∀ s ≤ r, normalCut r s = 0 ∧ normalRatio r s = 0) ∧
    (∀ s ≥ 2*r, normalCut r s = 1 ∧ normalRatio r s = (Real.sqrt s)⁻¹) ∧
    Y.Q = X₀.Q ∧ Y.ζ = X₀.ζ ∧ Y.η = X₀.η ∧ Y.frameChart = X₀.frameChart ∧
    ContDiff ℝ ∞ Y.Φambient ∧
    (∀ z : Fin X₀.arity → SU2,
      let A : Matrix2 := z i
      let B : Matrix2 := z j
      let C := A * B * star A * star B - 1
      Y.Φambient (fun k => (z k : Matrix2)) = Y.Φ z ∧
      ASDAdjoint.modelMatrix (Y.Φ z) =
        (if b then normalRatio r (normalScale A) • skewTracePart ((A - star A) * skewTracePart C)
          else normalCut r (normalScale A) • skewTracePart C)) ∧
    (∀ (g : SU2) z, ASDAdjoint.modelMatrix (Y.Φ (fun k => g * z k * g⁻¹)) =
      (g : Matrix2) * ASDAdjoint.modelMatrix (Y.Φ z) * (g⁻¹ : SU2)) ∧
    (∀ z : Fin X₀.arity → SU2, (∀ k l, z k * z l = z l * z k) → Y.Φ z = 0) ∧
    ∀ (a v : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X₀ a v)
      (g : ASDConfiguration.SmoothGauge S.bundle),
      ASDConfiguration.Intertwines S.bundle g (F.A 0) (F.A 0) →
      ActualNativeDirectionConjugates S g v v →
      (∀ q : PhysicalPoint S, ¬ ∃ c : ℂ, ∀ w : S.bundle.Fiber q, g.map q w = c • w) →
      ∀ (t : ℝ) (T : ASDClosedGraph.TwoForm S.bundle),
        fixedPhysicalAtomRead S Y (F.A t) T → ∀ q, T q = 0

theorem the_two_original_charged_probes_have_the_same_geometry_and_zero_commuting_values :
    ExpectedActualChargedBodyAtomPairB3047.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X₀ i j r hr b Y
  have hz (z : Fin X₀.arity → SU2) (hh : ∀ k l, z k * z l = z l * z k) : Y.Φ z = 0 := by
    have h := congrArg (fun w : SU2 => (w : Matrix2)) (hh i j)
    change (z i : Matrix2) * (z j : Matrix2) = (z j : Matrix2) * (z i : Matrix2) at h
    change chargedAmbient i j r b (fun k => (z k : Matrix2)) = 0
    simp [chargedAmbient,normalCom,h]
  refine ⟨cutSmooth r,ratioSmooth r hr,normalLow r hr,normalHigh r hr,rfl,rfl,rfl,rfl,
    Y.smoothΦ,?_,Y.equivariantΦ,hz,?_⟩
  · intro z A B C
    refine ⟨Y.stableΦ z,?_⟩
    change ASDAdjoint.modelMatrix (chargedAmbient i j r b (fun k => (z k : Matrix2))) = _
    rw [ambientRead]
    simp only [prM_eq,comFormula,A,B,C]
  · intro a v F g hg hv hn t T ht
    let G := chargedChart S X₀ i j r hr b a v F
    exact (the_same_original_affine_loops_commute_and_the_actual_fixed_atoms_vanish
      S Y a v G g hg hv hn hz t).2.2 T ht

def normalDiag (u₀ : ℂ) : Matrix2 := !![u₀,0;0,star u₀]

private theorem diagComm (u₀ v₀ : ℂ) :
    normalDiag u₀ * normalDiag v₀ = normalDiag v₀ * normalDiag u₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalDiag,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

private theorem diagUnit (u₀ : ℂ) (hu : u₀ * star u₀ = 1) :
    normalDiag u₀ * star (normalDiag u₀) = 1 ∧
      star (normalDiag u₀) * normalDiag u₀ = 1 := by
  change u₀ * (starRingEnd ℂ) u₀ = 1 at hu
  have hu' := (mul_comm ((starRingEnd ℂ) u₀) u₀).trans hu
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [normalDiag, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply,hu,hu']

private theorem diagSkew (u₀ : ℂ) :
    normalDiag u₀ - star (normalDiag u₀) = (2*u₀.im) • H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalDiag,Matrix.star_apply,H,Matrix.smul_apply,Complex.real_smul]
  all_goals apply Complex.ext <;> simp <;> ring

private theorem diagScale (u₀ : ℂ) : normalScale (normalDiag u₀) = 4*u₀.im^2 := by
  rw [normalScale,diagSkew]
  simp [H,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Complex.real_smul]
  <;> ring

private theorem diagAd (u₀ : ℂ) (hu : u₀ * star u₀ = 1) (c : ℝ) (x : ℂ) :
    normalDiag u₀ * (c • H + X x) * star (normalDiag u₀) = c • H + X (u₀^2*x) := by
  change u₀ * (starRingEnd ℂ) u₀ = 1 at hu
  have hu' := (mul_comm ((starRingEnd ℂ) u₀) u₀).trans hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalDiag,Matrix.mul_apply,Matrix.star_apply,Matrix.smul_apply,Fin.sum_univ_two,
      Complex.real_smul,H,X]
  all_goals first | ring1 | (rw [mul_right_comm,hu]; ring1) | (rw [mul_right_comm,hu']; ring1)

private theorem diagIZ (z : ℂ) : H * X z = X (Complex.I*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H,X,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals ring

private theorem diagCombine (x y u₀ v₀ : ℂ) (c d : ℝ) :
    (c • H + X x) + (d • H + X (u₀^2*y)) - ((d • H + X y) + (c • H + X (v₀^2*x))) =
      X ((1-v₀^2)*x + (u₀^2-1)*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H,X,Matrix.smul_apply]
  all_goals ring

private theorem reduceJet (A B P Q : Matrix2)
    (hu : A * star A = 1) (hv : B * star B = 1) (hu' : star A * A = 1)
    (hcomm : A * B = B * A) :
    (P * A * B + A * (Q * B) - (Q * B * A + B * (P * A))) * star A * star B =
      P + A * Q * star A - (Q + B * P * star B) := by
  have hm (R : Matrix2) : R * A * star A = R := by rw [mul_assoc,hu,mul_one]
  have hn (R : Matrix2) : R * B * star B = R := by rw [mul_assoc,hv,mul_one]
  have hk (R : Matrix2) : R * A * B = R * B * A := by rw [mul_assoc,hcomm,← mul_assoc]
  have hba : B * star A = star A * B := by
    calc
      _ = (star A * A) * (B * star A) := by rw [hu',one_mul]
      _ = star A * (A * B) * star A := by simp only [mul_assoc]
      _ = star A * B := by rw [hcomm,← mul_assoc,hm]
  have hmove : A * Q * B * star A = A * Q * star A * B := by
    rw [mul_assoc _ B (star A),hba,← mul_assoc]
  rw [← mul_assoc A Q B,← mul_assoc B P A,hk P]
  simp only [sub_mul,add_mul,hm,hn,hmove]

private theorem diagDelta (u₀ v₀ x y : ℂ) (c d : ℝ) (P Q : Matrix2)
    (hu : u₀ * star u₀ = 1) (hv : v₀ * star v₀ = 1)
    (hP : P * star (normalDiag u₀) = c • H + X x)
    (hQ : Q * star (normalDiag v₀) = d • H + X y) :
    (P * normalDiag v₀ + normalDiag u₀ * Q -
      (Q * normalDiag u₀ + normalDiag v₀ * P)) * star (normalDiag u₀) * star (normalDiag v₀) =
        X ((1-v₀^2)*x + (u₀^2-1)*y) := by
  have dp : P = (c • H + X x) * normalDiag u₀ := by
    rw [← hP,mul_assoc,(diagUnit _ hu).2,mul_one]
  have dq : Q = (d • H + X y) * normalDiag v₀ := by
    rw [← hQ,mul_assoc,(diagUnit _ hv).2,mul_one]
  rw [dp,dq,reduceJet _ _ _ _ (diagUnit _ hu).1 (diagUnit _ hv).1 (diagUnit _ hu).2 (diagComm _ _),
    diagAd _ hu,diagAd _ hv,diagCombine]

private theorem actualCommJet {A B : ℝ → Matrix2} {P Q : Matrix2}
    (hA : HasDerivAt A P 0) (hB : HasDerivAt B Q 0)
    (hc : A 0 * B 0 = B 0 * A 0) :
    HasDerivAt (fun t => normalCom (A t) (B t))
      ((P * B 0 + A 0 * Q - (Q * A 0 + B 0 * P)) * star (A 0) * star (B 0)) 0 := by
  have ha : HasDerivAt (fun t => star (A t)) (star P) 0 :=
    realStar.hasFDerivAt.comp_hasDerivAt 0 hA
  have hb : HasDerivAt (fun t => star (B t)) (star Q) 0 :=
    realStar.hasFDerivAt.comp_hasDerivAt 0 hB
  have hz : A 0 * B 0 - B 0 * A 0 = 0 := sub_eq_zero.mpr hc
  simpa only [normalCom,Pi.sub_apply,hz,zero_mul,add_zero] using
    mulJet (mulJet ((mulJet hA hB).sub (mulJet hB hA)) ha) hb

private theorem normalOriented (r : ℝ) (hr : 0 < r) (u₀ : ℂ) (hs : 2*r ≤ 4*u₀.im^2)
    (z : ℂ) :
    normalRatio r (4*u₀.im^2) • prM ((normalDiag u₀ - star (normalDiag u₀)) * X z) =
      X ((if 0 ≤ u₀.im then Complex.I else -Complex.I)*z) := by
  have hn : u₀.im ≠ 0 := by intro h; rw [h] at hs; linarith
  rw [(normalHigh r hr _ hs).2, diagSkew,smul_mul_assoc,diagIZ,map_smul,prM_root,smul_smul]
  rw [show 4*u₀.im^2 = (2*u₀.im)^2 by ring,Real.sqrt_sq_eq_abs]
  split
  · next h =>
      rw [abs_of_nonneg (by positivity),inv_mul_cancel₀ (by positivity),one_smul]
  · next h =>
      have hneg : 2*u₀.im < 0 := by linarith
      rw [abs_of_neg hneg,inv_neg,neg_mul,inv_mul_cancel₀ hneg.ne,neg_smul,one_smul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X]

private theorem tangentScale {A : ℝ → Matrix2} {P : Matrix2}
    (hA : HasDerivAt A P 0) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    DifferentiableAt ℝ (fun t => f (normalScale (A t))) 0 :=
  (hf.differentiable (by simp) _).comp 0
    ((scaleSmooth.differentiable (by simp) _).comp 0 hA.differentiableAt)

private theorem noScalarDrift {s : ℝ → ℝ} (hs : DifferentiableAt ℝ s 0)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ℝ → V} {P : V} (hL : HasDerivAt L P 0) (hz : L 0 = 0) :
    HasDerivAt (fun t => s t • L t) (s 0 • P) 0 := by
  have hv := hs.hasDerivAt.smul hL
  simp only [hz,smul_zero,zero_add,add_zero] at hv
  exact hv

private theorem velocityLine {n : ℕ} (h D : Fin n → Matrix2) :
    HasDerivAt (fun t : ℝ => h + t • D) D 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add h

private theorem signedPair {n : ℕ} (i j : Fin n) (r : ℝ) (hr : 0 < r) (b : Bool)
    (h D : Fin n → Matrix2) (u₀ v₀ x y : ℂ) (c d : ℝ)
    (hu : u₀ * star u₀ = 1) (hv : v₀ * star v₀ = 1)
    (hs : 2*r ≤ 4*u₀.im^2) (ha : h i = normalDiag u₀) (hb : h j = normalDiag v₀)
    (hp : D i * star (h i) = c • H + X x) (hq : D j * star (h j) = d • H + X y) :
    let z := (1-v₀^2)*x + (u₀^2-1)*y
    ASDAdjoint.modelMatrix (fderiv ℝ (chargedAmbient i j r b) h D) =
      X (if b then (if 0 ≤ u₀.im then Complex.I else -Complex.I)*z else z) := by
  intro z
  let l := fun t : ℝ => h + t • D
  have hl : HasDerivAt l D 0 := velocityLine h D
  have l0 : l 0 = h := by simp [l]
  let A := fun t => l t i
  let B := fun t => l t j
  have hA : HasDerivAt A (D i) 0 := hasDerivAt_pi.mp hl i
  have hB : HasDerivAt B (D j) 0 := hasDerivAt_pi.mp hl j
  have a0 : A 0 = normalDiag u₀ := by simp only [A,l0,ha]
  have b0 : B 0 = normalDiag v₀ := by simp only [B,l0,hb]
  have e : A 0 * B 0 = B 0 * A 0 := by rw [a0,b0,diagComm]
  let T := fun t => normalCom (A t) (B t)
  have ht : HasDerivAt T (X z) 0 := by
    have hx := actualCommJet hA hB e
    rw [ha] at hp
    rw [hb] at hq
    rw [a0,b0,diagDelta u₀ v₀ x y c d _ _ hu hv hp hq] at hx
    exact hx
  have tz : T 0 = 0 := by simp [T,normalCom,e]
  have hc : HasDerivAt (fun t => actualRead (chargedAmbient i j r b (l t)))
      (actualRead (fderiv ℝ (chargedAmbient i j r b) h D)) 0 := by
    have dd := ((ambientSmooth i j r hr b).differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 hl
    rw [l0] at dd
    exact actualRead.hasFDerivAt.comp_hasDerivAt 0 dd
  have hd : HasDerivAt (fun t => prM (T t)) (X z) 0 := by
    have hh : HasDerivAt (fun t => prM (T t)) (prM (X z)) 0 :=
      prM.hasFDerivAt.comp_hasDerivAt 0 ht
    rw [prM_root] at hh
    exact hh
  have readback (t : ℝ) : actualRead (chargedAmbient i j r b (l t)) =
      if b then normalRatio r (normalScale (A t)) • prM ((A t - star (A t)) * prM (T t))
      else normalCut r (normalScale (A t)) • prM (T t) :=
    (actualRead_eq _).trans (ambientRead i j r b (l t))
  have hh := hc.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t => (readback t).symm))
  refine (actualRead_eq _).symm.trans (hh.unique ?_)
  cases b
  · have hd₀ := noScalarDrift (tangentScale hA _ (cutSmooth r)) hd
      (by simp only [tz,map_zero])
    rw [a0,diagScale,(normalHigh r hr _ hs).1,one_smul] at hd₀
    exact hd₀
  · have ha' : HasDerivAt (fun t => star (A t)) (star (D i)) 0 :=
      realStar.hasFDerivAt.comp_hasDerivAt 0 hA
    have hu₁ := mulJet (hA.sub ha') hd
    simp only [Pi.sub_apply,tz,map_zero,mul_zero,zero_add] at hu₁
    have hu₂ := prM.hasFDerivAt.comp_hasDerivAt 0 hu₁
    have hh' := noScalarDrift (tangentScale hA _ (ratioSmooth r hr)) hu₂
      (by simp only [Function.comp_apply,tz,map_zero,mul_zero])
    rw [a0,diagScale,normalOriented r hr u₀ hs z] at hh'
    exact hh'

private theorem detectsVelocity (r : ℝ) (hr : 0 < r) (b : Bool) (u₀ v₀ x y : ℂ)
    (hs : 2*r ≤ 4*u₀.im^2) (hx : x = 0) :
    let z := (1-v₀^2)*x + (u₀^2-1)*y
    (if b then (if 0 ≤ u₀.im then Complex.I else -Complex.I)*z else z) = 0 ↔ y = 0 := by
  have hn : u₀^2 - 1 ≠ 0 := by
    intro hz
    have h : (u₀-1)*(u₀+1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp h with h|h
    · rw [sub_eq_zero.mp h] at hs; simp at hs; linarith
    · rw [eq_neg_of_add_eq_zero_left h] at hs; simp at hs; linarith
  cases b <;> by_cases ho : 0 ≤ u₀.im <;> simp [hx,mul_eq_zero,hn,ho]

def ExpectedSignedChargedBodyAmbientDerivativeB3047 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X₀ : Atom S) (i j : Fin X₀.arity) (r : ℝ) (hr : 0 < r) (b : Bool),
    let Y := chargedAtom S X₀ i j r hr b
    ∀ h D : Fin X₀.arity → Matrix2,
    ∀ (u₀ v₀ x y : ℂ) (c d : ℝ),
      u₀ * star u₀ = 1 → v₀ * star v₀ = 1 → 2*r ≤ 4*u₀.im^2 →
      h i = normalDiag u₀ → h j = normalDiag v₀ →
      D i * star (h i) = c • H + X x → D j * star (h j) = d • H + X y →
      let z := (1 - v₀^2)*x + (u₀^2 - 1)*y
      let w := if b then (if 0 ≤ u₀.im then Complex.I else -Complex.I) * z else z
      normalScale (h i) = 4*u₀.im^2 ∧
      ASDAdjoint.modelMatrix (fderiv ℝ Y.Φambient h D) = X w ∧
      (x = 0 → (w = 0 ↔ y = 0))

theorem the_actual_charged_probe_derivatives_are_z_and_the_oriented_i_z :
    ExpectedSignedChargedBodyAmbientDerivativeB3047.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X₀ i j r hr b Y h D u₀ v₀ x y c d hu hv hs ha hb hp hq z w
  refine ⟨?_,signedPair i j r hr b h D u₀ v₀ x y c d hu hv hs ha hb hp hq,?_⟩
  · rw [ha,diagScale]
  · exact detectsVelocity r hr b u₀ v₀ x y hs

#print axioms the_two_original_charged_probes_have_the_same_geometry_and_zero_commuting_values
#print axioms the_actual_charged_probe_derivatives_are_z_and_the_oriented_i_z

end KnotHolonomy.ProofExecution20261113.OriginalChargedProbesOfTheSameCompactBodyAtom
