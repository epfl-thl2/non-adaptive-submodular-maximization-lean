"""Build and check the research paper and Lean companion PDFs."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

paper = Path(__file__).resolve().parent
output = paper.parent / "output" / "pdf"
output.mkdir(exist_ok=True, parents=True)


def compile_tex(folder, stem):
    subprocess.run(["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error",
                    stem + ".tex"], cwd=folder, check=True)
    log = (folder / (stem + ".log")).read_text(errors="replace")
    for warning in ("Overfull", "undefined references", "multiply defined", "LaTeX Warning:"):
        if warning in log:
            raise RuntimeError(f"Check {stem}.log for {warning}")
    pdf = folder / (stem + ".pdf")
    text = subprocess.check_output(["pdftotext", str(pdf), "-"], text=True)
    for phrase in ("GPT-6.3 Asta", "Give tight bounds for the problem in the attached paper",
                   "Andrei Graur", "Anupam Gupta", "Madhusudhan Reddy Pittu", "Ola Svensson"):
        if phrase not in " ".join(text.split()):
            raise RuntimeError(f"Missing {phrase} in {pdf.name}")
    return pdf


def standalone(name):
    source = (paper / (name + ".tex")).read_text()
    return re.sub(r"(?m)^\\input\{(header|sections/[-a-z]+)\}$",
                  lambda m: standalone(m[1]).rstrip(), source)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        folder = Path(d)
        (folder / "main.tex").write_text(standalone("main"))
        article = compile_tex(folder, "main")
        (folder / "lean-companion.tex").write_text(standalone("lean-companion"))
        guide = compile_tex(folder, "lean-companion")
        shutil.copyfile(article, output / "ai-proof-tight-bounds.pdf")
        shutil.copyfile(guide, output / "lean-companion.pdf")
