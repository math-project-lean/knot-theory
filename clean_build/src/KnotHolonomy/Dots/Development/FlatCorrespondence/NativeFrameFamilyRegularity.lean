import KnotHolonomy.Dots.Development.FlatCorrespondence.SpatialFamilyDerivative
import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeFrameConnection

/-! True joint smoothness of the original spatial connection family obtained
from compatible full-SU2 frames, on the actual spatial tangent product. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {M T : Type*} [TopologicalSpace M] [TopologicalSpace T] [ChartedSpace H M] [ChartedSpace H' T]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ V H')
  [IsManifold I ∞ M] [IsManifold J ∞ T]

/-- Local joint native smoothness of the actual spatial gauge of zero uses
the true horizontal tangent inclusion and the native spatial derivative. -/
theorem spatialZeroGauge_contMDiffOn (s : Set M) (hs : IsOpen s) (F : M × T → SU2)
    (hF : ContMDiffOn (I.prod J) 𝓘(ℝ, Matrix2) ∞ (fun z => (F z : Matrix2)) (s ×ˢ univ)) :
    ContMDiffOn (I.tangent.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M × T =>
        manifoldGaugeTransform I 0 (fun x => F (x, z.2)) z.1.proj z.1.2) {z | z.1.proj ∈ s} := by
  have hp : ContMDiff (I.tangent.prod J) (I.prod J) ∞
      (fun z : TangentBundle I M × T => (z.1.proj, z.2)) :=
    ((Bundle.contMDiff_proj (TangentSpace I)).comp contMDiff_fst).prodMk contMDiff_snd
  have hi := matrix_conjTranspose_contDiff.contMDiff.comp_contMDiffOn
    (hF.comp hp.contMDiffOn (fun z hz => ⟨hz, mem_univ _⟩))
  have hd := spatialFamilyDerivative_contMDiffOn I J s hs (fun z => (F z : Matrix2)) hF
  have hm := (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).contMDiff.comp_contMDiffOn
    (hd.prodMk_space hi)
  convert! hm.neg using 1
  funext z
  simp only [manifoldGaugeTransform_apply, Pi.zero_apply, zero_apply, mul_zero, zero_mul, zero_sub]
  rfl

variable [I.Boundaryless] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : T → (FundamentalGroup M b →* SU2)) (F : ι → M × T → SU2)

/-- The genuine original family has joint native tangent-evaluation C∞.
The cover index may vary discontinuously; the proved local coefficient germ
removes it from the actual regularity argument. -/
theorem nativeFrameConnection_family_contMDiff
    (hF : ∀ t i j x, F j (x, t) * representationTransition C p (ρ t) i j x = F i (x, t))
    (hreg : ∀ i, ContMDiffOn (I.prod J) 𝓘(ℝ, Matrix2) ∞ (fun z => (F i z : Matrix2))
      (C.baseSet i ×ˢ univ)) :
    ContMDiff (I.tangent.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M × T => nativeFrameConnection I C (fun i x => F i (x, z.2)) z.1.proj z.1.2) := by
  have hd : ∀ t i x, x ∈ C.baseSet i →
      MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun y => (F i (y, t) : Matrix2)) x := by
    intro t i x hx
    have hf : MDifferentiableAt (I.prod J) 𝓘(ℝ, Matrix2) (fun z => (F i z : Matrix2)) (x, t) :=
      ((hreg i (x, t) ⟨hx, mem_univ _⟩).contMDiffAt
        (((C.isOpen_baseSet i).prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)).mdifferentiableAt (by simp)
    have hin : MDifferentiableAt I (I.prod J) (fun y : M => (y, t)) x :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    simpa only [Function.comp_def] using (hf.comp (f := fun y : M => (y, t)) x hin)
  intro z
  let i := C.indexAt z.1.proj
  have hi : z.1.proj ∈ C.baseSet i := C.mem_baseSet_at z.1.proj
  have hb : ContMDiff (I.tangent.prod J) I ∞ (fun w : TangentBundle I M × T => w.1.proj) :=
    (Bundle.contMDiff_proj (TangentSpace I)).comp contMDiff_fst
  have ho : IsOpen {w : TangentBundle I M × T | w.1.proj ∈ C.baseSet i} :=
    (C.isOpen_baseSet i).preimage hb.continuous
  have hg := spatialZeroGauge_contMDiffOn I J (C.baseSet i) (C.isOpen_baseSet i) (F i) (hreg i)
  apply ((hg z hi).contMDiffAt (ho.mem_nhds hi)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hi] with w hw
  exact congrArg (fun L => L w.1.2)
    (nativeFrameConnection_eq_local I C p (ρ w.2) (fun i x => F i (x, w.2))
      (hF w.2) (hd w.2) i hw)

end KnotHolonomy.Dots.Development.FlatCorrespondence
