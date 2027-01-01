import P053E29OriginalLocalQuotientAtlas
import P053N12OriginalCopiedCylinderJets
import P043N01NativeWeightBounds
import P037N01Weight
/-! The N01 scalar on an actual physical cylinder quotient. Its physical
value uses the literal raw clock; every native coordinate jet is copied
through the genuine quotient projection. Restricting the original positive
chart sources preserves the weight and both independent end rates. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderWeight
open P043LocalQuotientAtlas NativePositiveWeights P043N01
universe u v w
variable {Y Z : Type u} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H Y]
  (I : ModelWithCorners ℝ E H) {m n : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph (I.prod 𝓘(ℝ)) 𝓘(ℝ,NativeE m) (Y×ℝ) (NativeE m) ∞)
  (base : ZMod n → Diffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Y×ℝ) (Y×ℝ) ∞)
  (D : CoverData (I.prod 𝓘(ℝ)) C base (Z×ℝ))
  (clock : ∀p,(D.projection p).2=p.2)
  (gamma delta mu : ℝ)
local notation "A" => atlas (I.prod 𝓘(ℝ)) C base D

def weight : BaseWeight A where
  val p := signedCylinderValue gamma delta mu p.2
  pos p := signedCylinderValue_positive gamma delta mu p.2
  smooth i := by
    have he : (fun z => signedCylinderValue gamma delta mu ((A).projection i z).2)=
        fun z => signedCylinderValue gamma delta mu ((C i).symm z).2 :=
      funext (fun z => congrArg (signedCylinderValue gamma delta mu) (clock _))
    rw [he]
    exact (((signedCylinderValue_smooth gamma delta mu).contMDiff.comp contMDiff_snd).comp_contMDiffOn
      (C i).contMDiffOn_invFun).contDiffOn

theorem weight_value (p : Z×ℝ) :
    (weight I C base D clock gamma delta mu).val p=signedCylinderValue gamma delta mu p.2 := rfl

theorem weight_cover_readback (p : Y×ℝ) :
    (weight I C base D clock gamma delta mu).val (D.projection p)=signedCylinderValue gamma delta mu p.2 :=
  congrArg (signedCylinderValue gamma delta mu) (clock p)

def nativeClock (i : ι) (z : NativeE m) : ℝ := ((A).projection i z).2

theorem nativeClock_continuousAt (i : ι) {z : NativeE m} (hz : z∈(A).domain i) :
    ContinuousAt (nativeClock I C base D i) z :=
  continuous_snd.continuousAt.comp
    (((A).projection_continuous i).continuousAt (((A).domain_open i).mem_nhds hz))

def conjugatingPsi (p : Z×ℝ) : ℝ := ((weight I C base D clock gamma delta mu).val p)⁻¹

theorem physical_eq_reciprocal_conjugatingPsi (p : Z×ℝ) :
    (weight I C base D clock gamma delta mu).val p=
      (conjugatingPsi I C base D clock gamma delta mu p)⁻¹ := by
  simp only [conjugatingPsi,inv_inv]

theorem weight_common_band (hgamma : 0<gamma) (p : Z×ℝ)
    (hp : p.2∈Ioo (2+gamma/3) (2+2*gamma/3)) :
    (weight I C base D clock gamma delta mu).val p=P037N01Weight.weight (-delta) p :=
  signedCylinderValue_common_band hgamma delta mu hp

theorem reciprocal_common_band (hgamma : 0<gamma) (p : Z×ℝ)
    (hp : p.2∈Ioo (2+gamma/3) (2+2*gamma/3)) :
    conjugatingPsi I C base D clock gamma delta mu p=P037N01Weight.weight delta p := by
  change (signedCylinderValue gamma delta mu p.2)⁻¹=Real.exp (delta*p.2)
  rw [signedCylinderValue_common_band hgamma delta mu hp,←Real.exp_neg]
  congr 1
  ring

/-- The original P037 positive-exponential reciprocal API is called at
this actual physical cylinder point, with no global exponential extension. -/
theorem original_reciprocal_call (hgamma : 0<gamma) (p : Z×ℝ)
    (hp : p.2∈Ioo (2+gamma/3) (2+2*gamma/3)) :
    (weight I C base D clock gamma delta mu).val p=P037N01Weight.weight (-delta) p := by
  calc
    _ = (conjugatingPsi I C base D clock gamma delta mu p)⁻¹ :=
      physical_eq_reciprocal_conjugatingPsi I C base D clock gamma delta mu p
    _ = (P037N01Weight.weight delta p)⁻¹ :=
      congrArg Inv.inv (reciprocal_common_band I C base D clock gamma delta mu hgamma p hp)
    _ = _ := P037N01Weight.reciprocal_weight delta p

theorem native_upper_jets (hgamma : 0<gamma) (i : ι) {z : NativeE m}
    (hz : z∈(A).domain i) (ht : 2+gamma/4<nativeClock I C base D i z) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => (weight I C base D clock gamma delta mu).val ((A).projection i y)) z=
      iteratedFDeriv ℝ j (fun y => Real.exp (-delta*nativeClock I C base D i y)) z :=
  copied_signedCylinder_upper_jets hgamma delta mu (nativeClock I C base D i)
    (nativeClock_continuousAt I C base D i hz) ht j

theorem native_upper_reciprocal_jets (hgamma : 0<gamma) (i : ι) {z : NativeE m}
    (hz : z∈(A).domain i) (ht : 2+gamma/4<nativeClock I C base D i z) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => ((weight I C base D clock gamma delta mu).val ((A).projection i y))⁻¹) z=
      iteratedFDeriv ℝ j (fun y => Real.exp (delta*nativeClock I C base D i y)) z :=
  copied_signedCylinder_upper_reciprocal_jets hgamma delta mu (nativeClock I C base D i)
    (nativeClock_continuousAt I C base D i hz) ht j

theorem native_lower_jets (hgamma : 0<gamma) (i : ι) {z : NativeE m}
    (hz : z∈(A).domain i) (ht : nativeClock I C base D i z<2+gamma/12) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => (weight I C base D clock gamma delta mu).val ((A).projection i y)) z=
      iteratedFDeriv ℝ j (fun y => Real.exp (mu*(nativeClock I C base D i y-2))) z :=
  copied_signedCylinder_lower_jets hgamma delta mu (nativeClock I C base D i)
    (nativeClock_continuousAt I C base D i hz) ht j

theorem native_lower_reciprocal_jets (hgamma : 0<gamma) (i : ι) {z : NativeE m}
    (hz : z∈(A).domain i) (ht : nativeClock I C base D i z<2+gamma/12) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => ((weight I C base D clock gamma delta mu).val ((A).projection i y))⁻¹) z=
      iteratedFDeriv ℝ j (fun y => Real.exp (-mu*(nativeClock I C base D i y-2))) z :=
  copied_signedCylinder_lower_reciprocal_jets hgamma delta mu (nativeClock I C base D i)
    (nativeClock_continuousAt I C base D i hz) ht j

def native_finite_compact_jets :=
  native_weight_finite_compact_jets A (weight I C base D clock gamma delta mu)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderWeight
