import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFibers
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverDeckGauge
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter
open scoped _root_.Topology ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open CompatibleCover NormalCone
open KnotHolonomy.Analysis.SU2AngularConnection
open scoped Matrix

namespace KnotHolonomy.ProofExecution20261113.OriginalPrescribedRootLiftsTheSmoothNormalRotation

/-- Rotate the branch cut along with the value at the marked point.  This
works even when g x itself is on the negative real axis.  The preimage is
taken relative to U, since the input can be discontinuous elsewhere. -/
private theorem relativeArgument
    (U : Set (Model 2)) (hU : IsOpen U)
    (x : Model 2) (hx : x ∈ U)
    (g : Model 2 → Circle)
    (hg : ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) U) :
    ∃ (V : Set (Model 2)) (a : Model 2 → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContDiffOn ℝ ∞ a V ∧ a x = 0 ∧
      ∀ y ∈ V, g y = g x * Circle.exp (a y) := by
  let q : Model 2 → Circle := fun y => g y / g x
  let f : Model 2 → ℂ := fun y => (q y : ℂ)
  have hf : ContDiffOn ℝ ∞ f U := by
    have hd := hg.div_const (g x : ℂ)
    exact hd.congr fun y _ => Circle.coe_div (g y) (g x)
  have hfx : f x = 1 := by
    simp [f, q]
  let V := U ∩ f ⁻¹' Complex.slitPlane
  have hV : IsOpen V :=
    hf.continuousOn.isOpen_inter_preimage hU Complex.isOpen_slitPlane
  have hxV : x ∈ V := by
    refine ⟨hx, ?_⟩
    change f x ∈ Complex.slitPlane
    rw [hfx]
    exact Complex.one_mem_slitPlane
  have hVU : V ⊆ U := fun _ hy => hy.1
  have hmap : MapsTo f V Complex.slitPlane := fun _ hy => hy.2
  have hlog : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane := by
    intro z hz
    have hl : ContDiffAt ℂ ∞ Complex.log z := Complex.contDiffAt_log hz
    exact (hl.restrict_scalars ℝ).contDiffWithinAt
  have hlf : ContDiffOn ℝ ∞ (fun y => Complex.log (f y)) V :=
    hlog.comp (hf.mono hVU) hmap
  let a : Model 2 → ℝ := fun y => (Complex.log (f y)).im
  have ha : ContDiffOn ℝ ∞ a V :=
    Complex.imCLM.contDiff.comp_contDiffOn hlf
  have hax : a x = 0 := by
    change (Complex.log (f x)).im = 0
    rw [hfx, Complex.log_im, Complex.arg_one]
  refine ⟨V, a, hV, hxV, hVU, ha, hax, ?_⟩
  intro y _hy
  have he : Circle.exp (a y) = q y := by
    change Circle.exp (Complex.log (q y : ℂ)).im = q y
    rw [Complex.log_im, Circle.exp_arg]
  rw [he, mul_comm]
  exact (div_mul_cancel (g y) (g x)).symm

/-- Divide the real increment before multiplying by the chosen initial
root.  This keeps the value of the marked lift independent of the
principal argument of that root. -/
private theorem divideArgument
    (ν : ℕ) (hν : 0 < ν)
    (V : Set (Model 2)) (x : Model 2)
    (g : Model 2 → Circle) (c : Circle) (hc : c ^ ν = g x)
    (b : Model 2 → ℝ) (hb : ContDiffOn ℝ ∞ b V)
    (hbx : b x = 0)
    (he : ∀ y ∈ V, g y = g x * Circle.exp (b y)) :
    ∃ (h : Model 2 → Circle) (a : Model 2 → ℝ),
      h x = c ∧ ContDiffOn ℝ ∞ a V ∧ a x = 0 ∧
      ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V ∧
      ContDiffOn ℝ ∞ (fun y => (((h y)⁻¹ : Circle) : ℂ)) V ∧
      (∀ y ∈ V, h y ^ ν = g y) ∧
      ∀ y ∈ V, h y = c * Circle.exp (a y) ∧
        g y = g x * Circle.exp ((ν : ℝ) * a y) := by
  let a : Model 2 → ℝ := fun y => b y / (ν : ℝ)
  let h : Model 2 → Circle := fun y => c * Circle.exp (a y)
  have hpos : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
  have ha : ContDiffOn ℝ ∞ a V := hb.div_const (ν : ℝ)
  have hax : a x = 0 := by
    simp [a, hbx]
  have hhx : h x = c := by
    simp [h, hax]
  have hscale (y : Model 2) : (ν : ℝ) * a y = b y :=
    mul_div_cancel₀ (b y) hpos
  have hcast : ContDiffOn ℝ ∞ (fun y => (a y : ℂ)) V :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ha
  have hei : ContDiffOn ℝ ∞
      (fun y => Complex.exp ((a y : ℂ) * Complex.I)) V :=
    (hcast.mul contDiffOn_const).cexp
  have hh : ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V := by
    simp only [h, Circle.coe_mul, Circle.coe_exp]
    exact contDiffOn_const.mul hei
  have hhi : ContDiffOn ℝ ∞ (fun y => (((h y)⁻¹ : Circle) : ℂ)) V := by
    simp only [Circle.coe_inv]
    exact hh.inv fun y _ => Circle.coe_ne_zero (h y)
  refine ⟨h, a, hhx, ha, hax, hh, hhi, ?_, ?_⟩
  · intro y hy
    change (c * Circle.exp (a y)) ^ ν = g y
    rw [mul_pow, hc, ← Circle.exp_natCast_mul, hscale]
    exact (he y hy).symm
  · intro y hy
    refine ⟨rfl, ?_⟩
    rw [hscale]
    exact he y hy

/-- Smoothness in both variables, including v = 0, follows by transporting
complex multiplication through the actual orthonormal normal coordinate. -/
private theorem smoothFamily
    (V : Set (Model 2)) (h : Model 2 → Circle)
    (hh : ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V) :
    ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => normalRotation (h p.1) p.2)
      (V ×ˢ (univ : Set (Model 2))) := by
  let D := V ×ˢ (univ : Set (Model 2))
  have hfst : MapsTo (Prod.fst : Model 2 × Model 2 → Model 2) D V :=
    fun _ hp => hp.1
  have hleft : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => (h p.1 : ℂ)) D :=
    hh.comp contDiff_fst.contDiffOn hfst
  have hright : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => normalComplexCLM p.2) D :=
    (normalComplexCLM.contDiff.comp contDiff_snd).contDiffOn
  have hm : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => (h p.1 : ℂ) * normalComplexCLM p.2) D :=
    hleft.mul hright
  have hr := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp_contDiffOn hm
  refine hr.congr ?_
  intro p _hp
  change normalRotation (h p.1) p.2 =
    Complex.orthonormalBasisOneI.repr ((h p.1 : ℂ) * normalComplexCLM p.2)
  rw [← normalRotation_complex]
  exact (Complex.orthonormalBasisOneI.repr.apply_symm_apply _).symm

/-- Both intertwining laws are literal identities on the entire plane.
Their proof uses the integer angle map only as a function. -/
private theorem bothCoverLaws
    (ν : ℕ) (V : Set (Model 2))
    (g h : Model 2 → Circle)
    (hp : ∀ y ∈ V, h y ^ ν = g y) :
    (∀ y ∈ V, ((h y)⁻¹) ^ ν = (g y)⁻¹) ∧
    ∀ y ∈ V, ∀ v : Model 2,
      coverMap ν (normalRotation (h y) v) =
        normalRotation (g y) (coverMap ν v) ∧
      coverMap ν (normalRotation (h y)⁻¹ v) =
        normalRotation (g y)⁻¹ (coverMap ν v) := by
  have hi : ∀ y ∈ V, ((h y)⁻¹) ^ ν = (g y)⁻¹ := by
    intro y hy
    rw [inv_pow, hp y hy]
  refine ⟨hi, ?_⟩
  intro y hy v
  constructor
  · rw [coverMap_rotation, hp y hy]
  · rw [coverMap_rotation, hi y hy]

/-- Read the two weights in the actual SU(2) matrix.  The negative power
acts on the first coordinate. -/
private theorem gaugeMatrix (ell : ℕ) (d : Circle) :
    (deckGauge ell d : Matrix2) =
      !![((d : ℂ) ^ ell)⁻¹, 0; 0, (d : ℂ) ^ ell] := by
  change (circleDiagonal ((d ^ ell)⁻¹) : Matrix2) = _
  rw [circleDiagonal_coe]
  simp only [Circle.coe_inv, Circle.coe_pow, inv_inv]

/-- Smoothness of all four coefficients is obtained on V, independently
of any behavior of the totalized normal phase at the origin. -/
private theorem smoothGaugeEntries
    (V : Set (Model 2)) (h : Model 2 → Circle)
    (hh : ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V) (ell : ℕ) :
    ∀ i j : Fin 2, ContDiffOn ℝ ∞
      (fun y => (deckGauge ell (h y) : Matrix2) i j) V := by
  have hp : ContDiffOn ℝ ∞ (fun y => (h y : ℂ) ^ ell) V := hh.pow ell
  have hpi : ContDiffOn ℝ ∞ (fun y => ((h y : ℂ) ^ ell)⁻¹) V :=
    hp.inv fun y _ => pow_ne_zero ell (Circle.coe_ne_zero (h y))
  intro i j
  simp only [gaugeMatrix]
  fin_cases i <;> fin_cases j
  · exact hpi
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hp

/-- The same branch supplies the two inverse changes of gauge.  On the
punctured plane, their action on the singular gauge agrees entry by
entry with the change in normal phase. -/
private theorem branchGaugeLaws
    (V : Set (Model 2)) (h : Model 2 → Circle)
    (hh : ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V)
    (hhi : ContDiffOn ℝ ∞ (fun y => (((h y)⁻¹ : Circle) : ℂ)) V) :
    ∀ ell : ℕ,
      (∀ i j : Fin 2, ContDiffOn ℝ ∞
        (fun y => (deckGauge ell (h y) : Matrix2) i j) V) ∧
      (∀ i j : Fin 2, ContDiffOn ℝ ∞
        (fun y => (deckGauge ell ((h y)⁻¹) : Matrix2) i j) V) ∧
      ∀ y ∈ V,
        (deckGauge ell (h y) : Matrix2) =
          !![((h y : ℂ) ^ ell)⁻¹, 0; 0, (h y : ℂ) ^ ell] ∧
        (deckGauge ell ((h y)⁻¹) : Matrix2) =
          !![(h y : ℂ) ^ ell, 0; 0, ((h y : ℂ) ^ ell)⁻¹] ∧
        deckGauge ell ((h y)⁻¹) = (deckGauge ell (h y))⁻¹ ∧
        (∀ d : Circle, deckGauge ell (h y * d) =
          deckGauge ell (h y) * deckGauge ell d) ∧
        ∀ v : Model 2, v ≠ 0 →
          killingGauge ell (normalRotation (h y) v) =
            deckGauge ell (h y) * killingGauge ell v ∧
          killingGauge ell (normalRotation (h y)⁻¹ v) =
            deckGauge ell ((h y)⁻¹) * killingGauge ell v ∧
          (deckGauge ell (h y) : Matrix2) 0 0 *
              ((normalPhase v : ℂ) ^ ell)⁻¹ =
            ((normalPhase (normalRotation (h y) v) : ℂ) ^ ell)⁻¹ ∧
          (deckGauge ell (h y) : Matrix2) 1 1 *
              (normalPhase v : ℂ) ^ ell =
            (normalPhase (normalRotation (h y) v) : ℂ) ^ ell := by
  intro ell
  refine ⟨smoothGaugeEntries V h hh ell,
    smoothGaugeEntries V (fun y => (h y)⁻¹) hhi ell, ?_⟩
  intro y _hy
  have hinv : deckGauge ell ((h y)⁻¹) = (deckGauge ell (h y))⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← deckGauge_mul, mul_inv_cancel, deckGauge_one]
  have hmat : (deckGauge ell ((h y)⁻¹) : Matrix2) =
      !![(h y : ℂ) ^ ell, 0; 0, ((h y : ℂ) ^ ell)⁻¹] := by
    rw [gaugeMatrix, Circle.coe_inv, inv_pow, inv_inv]
  refine ⟨gaugeMatrix ell (h y), hmat, hinv, deckGauge_mul ell (h y), ?_⟩
  intro v hv
  refine ⟨killingGauge_rotation ell (h y) hv,
    killingGauge_rotation ell (h y)⁻¹ hv, ?_, ?_⟩
  · rw [gaugeMatrix, normalPhase_rotation (h y) hv, Circle.coe_mul, mul_pow]
    change ((h y : ℂ) ^ ell)⁻¹ * ((normalPhase v : ℂ) ^ ell)⁻¹ =
      ((h y : ℂ) ^ ell * (normalPhase v : ℂ) ^ ell)⁻¹
    rw [mul_inv_rev, mul_comm]
  · simp [gaugeMatrix, normalPhase_rotation (h y) hv, mul_pow]

/-- A smooth lift with specified value and a real increment which vanishes
at the marked point.  The same neighborhood works in both directions. -/
theorem prescribedRootLiftsTheSmoothNormalRotation :
∀ (ν : ℕ), 0 < ν →
    ∀ (U : Set (Model 2)), IsOpen U →
    ∀ (x : Model 2), x ∈ U →
    ∀ (g : Model 2 → Circle),
    ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) U →
    ∀ (c : Circle), c ^ ν = g x →
    ∃ (V : Set (Model 2)) (h : Model 2 → Circle),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ h x = c ∧
      (∀ y ∈ V, h y ^ ν = g y) ∧
      (∀ y ∈ V, ((h y)⁻¹) ^ ν = (g y)⁻¹) ∧
      ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V ∧
      ContDiffOn ℝ ∞ (fun y => (((h y)⁻¹ : Circle) : ℂ)) V ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1) p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1)⁻¹ p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      (∀ y ∈ V, ∀ v : Model 2,
        coverMap ν (normalRotation (h y) v) =
          normalRotation (g y) (coverMap ν v) ∧
        coverMap ν (normalRotation (h y)⁻¹ v) =
          normalRotation (g y)⁻¹ (coverMap ν v)) ∧
      (∀ ell : ℕ,
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell (h y) : Matrix2) i j) V) ∧
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell ((h y)⁻¹) : Matrix2) i j) V) ∧
        ∀ y ∈ V,
          (deckGauge ell (h y) : Matrix2) =
            !![((h y : ℂ) ^ ell)⁻¹, 0; 0, (h y : ℂ) ^ ell] ∧
          (deckGauge ell ((h y)⁻¹) : Matrix2) =
            !![(h y : ℂ) ^ ell, 0; 0, ((h y : ℂ) ^ ell)⁻¹] ∧
          deckGauge ell ((h y)⁻¹) = (deckGauge ell (h y))⁻¹ ∧
          (∀ d : Circle, deckGauge ell (h y * d) =
            deckGauge ell (h y) * deckGauge ell d) ∧
          ∀ v : Model 2, v ≠ 0 →
            killingGauge ell (normalRotation (h y) v) =
              deckGauge ell (h y) * killingGauge ell v ∧
            killingGauge ell (normalRotation (h y)⁻¹ v) =
              deckGauge ell ((h y)⁻¹) * killingGauge ell v ∧
            (deckGauge ell (h y) : Matrix2) 0 0 *
                ((normalPhase v : ℂ) ^ ell)⁻¹ =
              ((normalPhase (normalRotation (h y) v) : ℂ) ^ ell)⁻¹ ∧
            (deckGauge ell (h y) : Matrix2) 1 1 *
                (normalPhase v : ℂ) ^ ell =
              (normalPhase (normalRotation (h y) v) : ℂ) ^ ell) ∧
      ∃ a : Model 2 → ℝ, ContDiffOn ℝ ∞ a V ∧ a x = 0 ∧
        ∀ y ∈ V, h y = c * Circle.exp (a y) ∧
          g y = g x * Circle.exp ((ν : ℝ) * a y) := by
  intro ν hν U hU x hx g hg c hc
  obtain ⟨V, b, hV, hxV, hVU, hb, hbx, he⟩ :=
    relativeArgument U hU x hx g hg
  obtain ⟨h, a, hhx, ha, hax, hh, hhi, hp, heq⟩ :=
    divideArgument ν hν V x g c hc b hb hbx he
  obtain ⟨hi, hcover⟩ := bothCoverLaws ν V g h hp
  exact ⟨V, h, hV, hxV, hVU, hhx, hp, hi, hh, hhi,
    smoothFamily V h hh, smoothFamily V (fun y => (h y)⁻¹) hhi,
    hcover, branchGaugeLaws V h hh hhi, a, ha, hax, heq⟩

private theorem checkedExpected :
  ∀ (ν : ℕ), 0 < ν →
    ∀ (U : Set (Model 2)), IsOpen U →
    ∀ (x : Model 2), x ∈ U →
    ∀ (g : Model 2 → Circle),
    ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) U →
    ∀ (c : Circle), c ^ ν = g x →
    ∃ (V : Set (Model 2)) (h : Model 2 → Circle),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ h x = c ∧
      (∀ y ∈ V, h y ^ ν = g y) ∧
      (∀ y ∈ V, ((h y)⁻¹) ^ ν = (g y)⁻¹) ∧
      ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V ∧
      ContDiffOn ℝ ∞ (fun y => (((h y)⁻¹ : Circle) : ℂ)) V ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1) p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1)⁻¹ p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      (∀ y ∈ V, ∀ v : Model 2,
        coverMap ν (normalRotation (h y) v) =
          normalRotation (g y) (coverMap ν v) ∧
        coverMap ν (normalRotation (h y)⁻¹ v) =
          normalRotation (g y)⁻¹ (coverMap ν v)) ∧
      (∀ ell : ℕ,
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell (h y) : Matrix2) i j) V) ∧
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell ((h y)⁻¹) : Matrix2) i j) V) ∧
        ∀ y ∈ V,
          (deckGauge ell (h y) : Matrix2) =
            !![((h y : ℂ) ^ ell)⁻¹, 0; 0, (h y : ℂ) ^ ell] ∧
          (deckGauge ell ((h y)⁻¹) : Matrix2) =
            !![(h y : ℂ) ^ ell, 0; 0, ((h y : ℂ) ^ ell)⁻¹] ∧
          deckGauge ell ((h y)⁻¹) = (deckGauge ell (h y))⁻¹ ∧
          (∀ d : Circle, deckGauge ell (h y * d) =
            deckGauge ell (h y) * deckGauge ell d) ∧
          ∀ v : Model 2, v ≠ 0 →
            killingGauge ell (normalRotation (h y) v) =
              deckGauge ell (h y) * killingGauge ell v ∧
            killingGauge ell (normalRotation (h y)⁻¹ v) =
              deckGauge ell ((h y)⁻¹) * killingGauge ell v ∧
            (deckGauge ell (h y) : Matrix2) 0 0 *
                ((normalPhase v : ℂ) ^ ell)⁻¹ =
              ((normalPhase (normalRotation (h y) v) : ℂ) ^ ell)⁻¹ ∧
            (deckGauge ell (h y) : Matrix2) 1 1 *
                (normalPhase v : ℂ) ^ ell =
              (normalPhase (normalRotation (h y) v) : ℂ) ^ ell) ∧
      ∃ a : Model 2 → ℝ, ContDiffOn ℝ ∞ a V ∧ a x = 0 ∧
        ∀ y ∈ V, h y = c * Circle.exp (a y) ∧
          g y = g x * Circle.exp ((ν : ℝ) * a y) := prescribedRootLiftsTheSmoothNormalRotation

end KnotHolonomy.ProofExecution20261113.OriginalPrescribedRootLiftsTheSmoothNormalRotation
