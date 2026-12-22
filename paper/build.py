"""Build the illustrated research note. See REPRODUCE.md."""
from layout import c, file

# Modules draw their pages in sequence.
import opening
import diagonal
import hessians
import limits
import paths
import sources

c.save()
print('Wrote',file.name)
