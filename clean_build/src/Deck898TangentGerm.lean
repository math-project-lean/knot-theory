import Deck898JointGate
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E F H M:Type*}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [TopologicalSpace H] (I:ModelWithCorners ℝ F H)
 [TopologicalSpace M] [ChartedSpace H M]

theorem deck898_tangent_covariance (f:E→M) (R:E→E) (D:M→M) (x:E)
 (h: (f ∘ R)=ᶠ[𝓝 x](D ∘ f))
 (hf:MDifferentiableAt 𝓘(ℝ,E) I f x)
 (hfr:MDifferentiableAt 𝓘(ℝ,E) I f (R x))
 (hr:MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) R x)
 (hd:MDifferentiableAt I I D (f x)) :
 (mfderiv 𝓘(ℝ,E) I f (R x)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) R x)=
 (tangentSpaceCast I (D (f x)) (f (R x))).toContinuousLinearMap.comp
 ((mfderiv I I D (f x)).comp (mfderiv 𝓘(ℝ,E) I f x)) := by
 have eq:=h.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=I)
 rw [mfderiv_comp x hfr hr,mfderiv_comp x hd hf] at eq
 exact eq

theorem deck898_local_inverse_representative
 (f:E→M) (q:M→E) (D:M→M) (S:Set E) (T:Set M)
 (oS:IsOpen S) (oT:IsOpen T)
 (sf:ContMDiffOn 𝓘(ℝ,E) I ∞ f S)
 (sq:ContMDiffOn I 𝓘(ℝ,E) ∞ q T)
 (sd:ContMDiff I I ∞ D)
 (qinto:MapsTo q T S) (right:RightInvOn q f T)
 (x:E) (hx:x∈S) (ht:D (f x)∈T) :
 let R:=q ∘ D ∘ f
 ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ R x ∧
 (f ∘ R)=ᶠ[𝓝 x](D ∘ f) ∧
 (mfderiv 𝓘(ℝ,E) I f (R x)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) R x)=
 (tangentSpaceCast I (D (f x)) (f (R x))).toContinuousLinearMap.comp
 ((mfderiv I I D (f x)).comp (mfderiv 𝓘(ℝ,E) I f x)) := by
 intro R
 have fx:=sf.contMDiffAt (oS.mem_nhds hx)
 have dx:=sd.contMDiffAt (x:=f x)
 have qx:=sq.contMDiffAt (oT.mem_nhds ht)
 have rx:ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ R x:=
   qx.comp x (dx.comp x fx)
 have fr:=sf.contMDiffAt (oS.mem_nhds (qinto ht))
 have near:(D ∘ f) ⁻¹' T∈𝓝 x:=
   (dx.continuousAt.comp fx.continuousAt).preimage_mem_nhds (oT.mem_nhds ht)
 have eq:(f ∘ R)=ᶠ[𝓝 x](D ∘ f):=by
   filter_upwards [near] with y hy
   exact right hy
 exact ⟨rx,eq,deck898_tangent_covariance I f R D x eq
   (fx.mdifferentiableAt (by simp)) (fr.mdifferentiableAt (by simp))
   (rx.mdifferentiableAt (by simp)) (dx.mdifferentiableAt (by simp))⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
